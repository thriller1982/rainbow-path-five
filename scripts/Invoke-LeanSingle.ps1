[CmdletBinding()]
param(
    [Parameter(Position=0,Mandatory=$true)][string]$Source,
    [switch]$LakeBuild,
    [switch]$TargetOnly,
    [ValidateRange(256,1024)][int]$MemoryMB=1024,
    [ValidateRange(15,600)][int]$TimeoutSeconds=180
)
$ErrorActionPreference='Stop'
$root=Split-Path $PSScriptRoot -Parent
Set-Location -LiteralPath $root
$loader=Join-Path (Split-Path $root -Parent) 'Enter-Lean.ps1'
if (Test-Path -LiteralPath $loader -PathType Leaf) { . $loader }
$mutex=[Threading.Mutex]::new($false,'Local\RainbowPathFiveLeanSingle')
$locked=$false
try {
    try {$locked=$mutex.WaitOne([TimeSpan]::FromMinutes(12))} catch [Threading.AbandonedMutexException] {$locked=$true}
    if (!$locked) {throw 'Another build held the compiler lock for 12 minutes.'}
    $dir=Join-Path $root '.build-logs'
    if (!(Test-Path -LiteralPath $dir)) {New-Item -ItemType Directory -Path $dir | Out-Null}
    if (((Get-Item -LiteralPath $dir -Force).Attributes -band [IO.FileAttributes]::ReparsePoint) -ne 0) {throw 'Build log path is a reparse point.'}
    $id=(Get-Date -Format 'yyyyMMdd-HHmmss-fff')+'-'+$PID
    $out=Join-Path $dir "$id.out.txt"
    $err=Join-Path $dir "$id.err.txt"
    $env:LEAN_PATH=$root
    $env:LEAN_NUM_THREADS='1'
    if ($LakeBuild) {
        $exe=(Get-Command lake).Source
        $argList=@('build')
        if ($TargetOnly) {
            if ($Source -notmatch '^RainbowFive(?:[/\\][A-Za-z0-9_]+)?\.lean$') {throw "Unexpected Lake module path: $Source"}
            $module=$Source.Substring(0,$Source.Length-5) -replace '[/\\]','.'
            $argList += "+$module"
        }
    } else {
        if ($Source -notmatch '^(RainbowFive(?:[/\\][A-Za-z0-9_]+)?|Audit)\.lean$') {throw "Unexpected Lean source path: $Source"}
        $exe=(Get-Command lean).Source
        $argList=@('-j1',"-M$MemoryMB",'--trust=0','-o',([IO.Path]::ChangeExtension($Source,'.olean')),$Source)
    }
    $p=Start-Process -FilePath $exe -ArgumentList $argList -WorkingDirectory $root -WindowStyle Hidden -RedirectStandardOutput $out -RedirectStandardError $err -PassThru
    $peak=0L
    $watch=[Diagnostics.Stopwatch]::StartNew()
    $stopped=''
    do {
        try {$p.Refresh(); $peak=[Math]::Max($peak,$p.PeakWorkingSet64)} catch {}
        if (!$p.HasExited) {
            if (!$LakeBuild -and $peak -gt $MemoryMB * 1MB) {$stopped='memory'}
            elseif ($watch.Elapsed.TotalSeconds -ge $TimeoutSeconds) {$stopped='timeout'}
            if ($stopped) {
                try {$p.Kill($true)} catch {if (!$p.HasExited) {throw}}
                if (!$p.WaitForExit(5000)) {throw 'Stopped compiler did not exit within five seconds.'}
            } else {Start-Sleep -Milliseconds 75}
        }
    } until ($p.HasExited)
    $p.WaitForExit()
    try {$peak=[Math]::Max($peak,$p.PeakWorkingSet64)} catch {}
    Get-Content -LiteralPath $out
    Get-Content -LiteralPath $err
    $code=$p.ExitCode
    if ($stopped -eq 'timeout') {$code=124; Write-Host "Compiler/child process tree stopped after $TimeoutSeconds seconds."}
    if (!$LakeBuild -and $peak -gt $MemoryMB * 1MB) {$code=125; Write-Host "Compiler exceeded $MemoryMB MiB of working set."}
    $csv=Join-Path $dir 'peak-working-set.csv'
    if (!(Test-Path -LiteralPath $csv)) {'target,exit,peak_working_set_bytes,lean_cap_mib,lake_parent,elapsed_seconds' | Set-Content -LiteralPath $csv -Encoding utf8}
    $seconds=$watch.Elapsed.TotalSeconds.ToString('0.000',[Globalization.CultureInfo]::InvariantCulture)
    "$Source,$code,$peak,$MemoryMB,$LakeBuild,$seconds" | Add-Content -LiteralPath $csv -Encoding utf8
    Write-Host "peak process working set: $([Math]::Round($peak / 1MB,1)) MiB"
    exit $code
} finally {
    if ($locked) {$mutex.ReleaseMutex()}
    $mutex.Dispose()
}