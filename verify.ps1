$ErrorActionPreference = "Stop"
$project = Split-Path -Parent $MyInvocation.MyCommand.Path
Push-Location $project
try {
  lake --no-ansi --wfail build Passive
  if ($LASTEXITCODE -ne 0) { throw "lake build Passive failed" }
  lake env lean -DautoImplicit=false -DwarningAsError=true Passive.lean
  if ($LASTEXITCODE -ne 0) { throw "direct Lean replay failed" }
  $audit = & lake env lean -DautoImplicit=false -DwarningAsError=true Audit.lean 2>&1
  if ($LASTEXITCODE -ne 0) { throw "Audit replay failed: $audit" }
  $audit | Write-Output
  & "$project/check-audit.ps1" -LogText ($audit -join [Environment]::NewLine)
  Write-Output "PASS: build, direct replay, axiom audit, and source token scan"
} finally {
  Pop-Location
}
