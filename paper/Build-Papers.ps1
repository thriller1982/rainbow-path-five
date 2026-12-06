[CmdletBinding()]
param([switch]$Render)
$ErrorActionPreference='Stop'
$Root=Split-Path $PSScriptRoot -Parent
Push-Location -LiteralPath $Root
try {
    if(!(Test-Path -LiteralPath 'paper/build')) {
        New-Item -ItemType Directory -Path 'paper/build' | Out-Null
    }
    foreach($lang in @('en','zh')) {
        & pandoc "paper/paper-$lang.md" --standalone -o "paper/paper-$lang.tex"
        if($LASTEXITCODE -ne 0){throw "Pandoc failed: $lang"}
        foreach($pass in 1,2) {
            $cmdOutput=& xelatex --disable-installer -interaction=nonstopmode -halt-on-error -output-directory=paper/build "paper/paper-$lang.tex" 2>&1
            if($LASTEXITCODE -ne 0){$cmdOutput | Select-Object -Last 35; throw "XeLaTeX failed: $lang"}
        }
        $log=[IO.File]::ReadAllText((Join-Path $Root "paper/build/paper-$lang.log"))
        if($log -match 'Missing character:|Overfull \\[hv]box|^! '){throw "Unsafe typesetting: $lang"}
        $pdf="paper-$lang.pdf"
        Copy-Item -LiteralPath "paper/build/$pdf" -Destination $pdf -Force
        $meta=& pdfinfo $pdf
        if($LASTEXITCODE -ne 0 -or !($meta -match '^Author:\s+thriller1982\s*$')){throw "PDF metadata check failed: $lang"}
        $meta | Select-String 'Title:|Author:|Pages:|Page size:'
        & pdftotext -bbox-layout -enc UTF-8 $pdf "paper/build/$lang.xml"
        if($LASTEXITCODE -ne 0){throw "PDF text extraction failed: $lang"}
        [xml]$x=[IO.File]::ReadAllText((Join-Path $Root "paper/build/$lang.xml"))
        $index=0
        foreach($page in $x.SelectNodes("//*[local-name()='page']")) {
            $index++
            $words=@($page.SelectNodes(".//*[local-name()='word']"))
            if($words.Count -eq 0){throw "Blank PDF page: $lang $index"}
            $oob=@($words | Where-Object {([double]$_.xMin -lt 58) -or ([double]$_.xMax -gt 537) -or ([double]$_.yMin -lt 58) -or ([double]$_.yMax -gt 822)})
            if($oob.Count -gt 0){throw "PDF text outside conservative bounds: $lang $index"}
            "$lang page ${index}: $($words.Count) positioned words; no clipping margin breach"
        }
        if($Render) {
            & pdftoppm -png -scale-to 930 $pdf "paper/build/$lang"
            if($LASTEXITCODE -ne 0){throw "Page render failed: $lang"}
        }
    }
} finally {Pop-Location}