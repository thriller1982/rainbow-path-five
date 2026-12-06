[CmdletBinding()]
param(
    [switch]$Clean,
    [ValidateRange(15,600)][int]$TimeoutSeconds=180
)
$ErrorActionPreference='Stop'
$root=(Resolve-Path -LiteralPath $PSScriptRoot).Path
Set-Location -LiteralPath $root
$loader=Join-Path (Split-Path $root -Parent) 'Enter-Lean.ps1'
if (Test-Path -LiteralPath $loader -PathType Leaf) { . $loader }
$version=& lean --version
if ($LASTEXITCODE -ne 0 -or "$version" -notmatch 'version 4\.14\.0(?:[, )]|$)') {throw "Lean 4.14.0 required; got $version"}
Write-Output $version
$run=Join-Path $root 'scripts\Invoke-LeanSingle.ps1'
$required=@('RainbowFive/Basic.lean','RainbowFive/Counting.lean','RainbowFive/Local.lean',
    'RainbowFive/Density.lean','RainbowFive/Cube.lean','RainbowFive.lean','Audit.lean')
function ProjectLeanSources([string]$path) {
    foreach ($entry in @(Get-ChildItem -LiteralPath $path -Force)) {
        if ($entry.Name -in @('.lake','.git','.build-logs')) {continue}
        if (($entry.Attributes -band [IO.FileAttributes]::ReparsePoint) -ne 0) {throw "Unexpected reparse point: $($entry.FullName)"}
        if ($entry.PSIsContainer) {ProjectLeanSources $entry.FullName}
        elseif ($entry.Extension -ceq '.lean') {$entry.FullName}
    }
}
function AssertLocalArtifact([string]$expected) {
    $actual=(Resolve-Path -LiteralPath $expected).Path
    if ($actual -cne $expected -or !$actual.StartsWith($root + [IO.Path]::DirectorySeparatorChar,[StringComparison]::OrdinalIgnoreCase)) {throw "Unexpected cleanup path: $actual"}
    if (((Get-Item -LiteralPath $actual -Force).Attributes -band [IO.FileAttributes]::ReparsePoint) -ne 0) {throw "Cleanup target is a reparse point: $actual"}
}
function AssertNoReparseChildren([string]$path) {
    foreach ($entry in @(Get-ChildItem -LiteralPath $path -Force)) {
        if (($entry.Attributes -band [IO.FileAttributes]::ReparsePoint) -ne 0) {throw "Unexpected reparse point in generated tree: $($entry.FullName)"}
        if ($entry.PSIsContainer) {AssertNoReparseChildren $entry.FullName}
    }
}
$mutex=[Threading.Mutex]::new($false,'Local\RainbowPathFiveLeanSingle')
$locked=$false
try {
    try {$locked=$mutex.WaitOne([TimeSpan]::FromMinutes(12))} catch [Threading.AbandonedMutexException] {$locked=$true}
    if (!$locked) {throw 'Another build held the compiler lock for 12 minutes.'}
    $missing=@($required | Where-Object {!(Test-Path -LiteralPath $_ -PathType Leaf)})
    if ($missing.Count -gt 0) {throw "Missing required modules: $($missing -join ', ')"}
    $sourceFiles=@(ProjectLeanSources $root)
    $find=@(Select-String -LiteralPath $sourceFiles -Pattern '\b(sorry|admit|axiom|native_decide|unsafe)\b')
    if ($find.Count -gt 0) {$find | Write-Output; throw 'Proof-escape scan failed.'}
    $toml=Get-Content 'lakefile.toml' -Raw
    foreach ($arg in @('-j1','-M1024','--trust=0')) {
        if (!$toml.Contains('"' + $arg + '"')) {throw "Lake config lacks $arg"}
    }
    if ($toml -match '(?m)^\s*\[\[require\]\]') {throw 'External Lake dependencies are not permitted.'}
    $paths=@{}
    $link=@{}
    $files=[Collections.Generic.List[string]]::new()
    foreach ($path in $sourceFiles) {
        $rel=[IO.Path]::GetRelativePath($root,$path).Replace('\','/')
        if ($rel -ceq 'Audit.lean') {continue}
        if ($rel -cnotmatch '^RainbowFive(?:/[A-Za-z0-9_]+)?\.lean$') {throw "Unexpected source outside the project modules: $rel"}
        $name=$rel.Substring(0,$rel.Length-5).Replace('/','.')
        $paths[$name]=$rel
    }
    foreach ($item in $sourceFiles) {
        $req=[Collections.Generic.List[string]]::new()
        foreach ($entry in @(Select-String -LiteralPath $item -Pattern '^\s*import\s+')) {
            if ($entry.Line -cnotmatch '^\s*import\s+(Init(?:\.[A-Za-z0-9_]+)*|RainbowFive(?:\.[A-Za-z0-9_]+)?)\s*$') {throw "Unexpected import: $($entry.Line)"}
            $name=$Matches[1]
            if ($name.StartsWith('RainbowFive')) {
                if (!$paths.ContainsKey($name)) {throw "Import missing from local sources: $name"}
                $req.Add($name)
            }
        }
        $r=[IO.Path]::GetRelativePath($root,$item).Replace('\','/')
        if ($r -cne 'Audit.lean') {$link[$r.Substring(0,$r.Length-5).Replace('/','.')]=@($req)}
    }
    $done=[Collections.Generic.HashSet[string]]::new([StringComparer]::Ordinal)
    while ($done.Count -lt $paths.Count) {
        $before=$done.Count
        foreach ($name in @($paths.Keys | Sort-Object)) {
            if ($done.Contains($name)) {continue}
            $missingDeps=@($link[$name] | Where-Object {!$done.Contains($_)})
            if ($missingDeps.Count -eq 0) {$null=$done.Add($name);$files.Add($paths[$name])}
        }
        if ($before -eq $done.Count) {throw 'A cycle prevents a strict serial build.'}
    }
    if ($Clean) {
        $lake=Join-Path $root '.lake'
        if (Test-Path -LiteralPath $lake) {AssertLocalArtifact $lake}
        $build=Join-Path $lake 'build'
        if (Test-Path -LiteralPath $build) {
            AssertLocalArtifact $build
            AssertNoReparseChildren $build
            Remove-Item -LiteralPath $build -Recurse -Force
        }
        foreach ($path in $sourceFiles) {
            foreach ($ext in @('.olean','.ilean')) {
                $obj=[IO.Path]::ChangeExtension($path,$ext)
                if (Test-Path -LiteralPath $obj -PathType Leaf) {AssertLocalArtifact $obj;Remove-Item -LiteralPath $obj -Force}
            }
        }
        Write-Output 'Cleared generated local Lean artifacts; sources and logs retained.'
    }
    foreach ($module in $files) {
        & $run $module -TimeoutSeconds $TimeoutSeconds
        if ($LASTEXITCODE -ne 0) {throw "Serial Lean check failed: $module (exit $LASTEXITCODE)"}
    }
    foreach ($module in $files) {
        & $run $module -LakeBuild -TargetOnly -TimeoutSeconds $TimeoutSeconds
        if ($LASTEXITCODE -ne 0) {throw "Serial Lake target failed: $module (exit $LASTEXITCODE)"}
    }
    & $run '(lake build)' -LakeBuild -TimeoutSeconds $TimeoutSeconds
    if ($LASTEXITCODE -ne 0) {throw "lake build failed (exit $LASTEXITCODE)"}
    $result=@(& $run 'Audit.lean' -TimeoutSeconds $TimeoutSeconds 2>&1)
    $code=$LASTEXITCODE
    $result | Write-Output
    if ($code -ne 0) {throw "Trust-0 public theorem audit failed (exit $code)"}
    $expected=@(Get-Content -LiteralPath 'Audit.lean' | ForEach-Object {
        if ($_ -cmatch '^\s*#print axioms\s+(\S+)\s*$') {$Matches[1]}
    })
    $heard=@($result | ForEach-Object {
        if ("$_" -cmatch "^'([^']+)' (depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\.?$") {
            $name=$Matches[1]
            if ($Matches.ContainsKey(3) -and $Matches[3].Length -gt 0) {
                foreach ($ax in ($Matches[3] -split ',')) {
                    if ($ax.Trim() -cnotin @('propext','Classical.choice','Quot.sound')) {throw "Unexpected dependency for $name : $ax"}
                }
            }
            $name
        }
    })
    if ($expected.Count -eq 0 -or $heard.Count -ne $expected.Count -or
        @(Compare-Object -ReferenceObject $expected -DifferenceObject $heard -CaseSensitive -SyncWindow 0).Count -ne 0) {
        throw "Incomplete or unexpected public audit: expected $($expected.Count) entries; got $($heard.Count)"
    }
    Write-Output "PASS: proof-escape and import scans, serial Lean/Lake builds, lake build, and trust-0 audit of $($heard.Count) named declarations."
} finally {
    if ($locked) {$mutex.ReleaseMutex()}
    $mutex.Dispose()
}