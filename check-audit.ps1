# Check the declarations we actually requested, including multiline pretty-printed lists.
param([Parameter(Mandatory)][string]$LogText)
$ErrorActionPreference = "Stop"
$requested = @(Get-Content "$PSScriptRoot/Audit.lean" | ForEach-Object {
    if ($_ -match '^#print axioms (\S+)') { $Matches[1] }
})
if (!$requested.Count) { throw "No axiom checks requested" }
$allowed = @("propext","Classical.choice","Quot.sound")
foreach ($name in $requested) {
    $decl = [regex]::Escape($name)
    $match = [regex]::Match($LogText, "'$decl'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")
    if (!$match.Success) { throw "Missing audit output for $name" }
    foreach ($item in ($match.Groups[1].Value -split ',')) {
        if ($item.Trim() -and $item.Trim() -cnotin $allowed) { throw "Unexpected axiom in $name -> $item" }
    }
}
$sources = @("$PSScriptRoot/Passive.lean","$PSScriptRoot/Audit.lean")
$sources += @(Get-ChildItem -LiteralPath "$PSScriptRoot/Passive" -Filter '*.lean' -Recurse -File | ForEach-Object FullName)
$hits = Select-String -LiteralPath $sources -Pattern '\b(sorry|admit|axiom|unsafe|implemented_by|extern)\b'
if ($hits) { throw "Unexpected source token in $($hits.Path)" }
Write-Output "Checked $($requested.Count) declarations against the standard axiom allowlist."
