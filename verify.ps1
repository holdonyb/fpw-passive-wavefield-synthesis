$ErrorActionPreference = "Stop"
$project = Split-Path -Parent $MyInvocation.MyCommand.Path
Push-Location $project
try {
  lake --no-ansi --wfail build Passive
  lake env lean -DautoImplicit=false -DwarningAsError=true Passive.lean
  lake env lean -DautoImplicit=false -DwarningAsError=true Audit.lean
  $hits = rg -n --glob '*.lean' '^\s*(sorry|axiom)\b' .
  if ($LASTEXITCODE -eq 0) {
    throw "Forbidden token found"
  }
  Write-Output "PASS: build, direct replay, axiom audit, and source token scan"
} finally {
  Pop-Location
}
