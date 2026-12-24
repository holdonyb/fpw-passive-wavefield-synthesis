$ErrorActionPreference = "Stop"
$project = Split-Path -Parent $MyInvocation.MyCommand.Path
Push-Location $project
try {
  lake --no-ansi --wfail build Passive
  if ($LASTEXITCODE -ne 0) { throw "lake build Passive failed" }
  lake env lean -DautoImplicit=false -DwarningAsError=true Passive.lean
  if ($LASTEXITCODE -ne 0) { throw "direct Lean replay failed" }
  lake env lean -DautoImplicit=false -DwarningAsError=true Audit.lean
  if ($LASTEXITCODE -ne 0) { throw "audit replay failed" }
  $hits = rg -n --glob '*.lean' '^\s*(sorry|axiom)\b' .
  if ($LASTEXITCODE -eq 0) {
    throw "Forbidden token found"
  }
  if ($LASTEXITCODE -gt 1) {
    throw "source scan failed"
  }
  Write-Output "PASS: build, direct replay, axiom audit, and source token scan"
} finally {
  Pop-Location
}
