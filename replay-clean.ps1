param(
  [string]$MathlibCacheRoot = "",
  [string]$OutputDirectory = ""
)

$ErrorActionPreference = "Stop"
$project = Split-Path -Parent $MyInvocation.MyCommand.Path
Push-Location $project
$oldLeanPath = $env:LEAN_PATH
try {
  $packageRoots = [System.Collections.Generic.List[string]]::new()

  function Add-LeanRoot([string]$candidate) {
    if ([string]::IsNullOrWhiteSpace($candidate)) { return }
    $resolved = Resolve-Path -LiteralPath $candidate -ErrorAction SilentlyContinue
    if ($null -eq $resolved) { return }
    $path = $resolved.Path
    if (-not $packageRoots.Contains($path)) { $packageRoots.Add($path) }
  }

  if (-not [string]::IsNullOrWhiteSpace($MathlibCacheRoot)) {
    Add-LeanRoot $MathlibCacheRoot
    $nested = Join-Path $MathlibCacheRoot "packages"
    if (Test-Path -LiteralPath $nested) {
      Get-ChildItem -LiteralPath $nested -Directory | ForEach-Object {
        Add-LeanRoot (Join-Path $_.FullName ".lake\build\lib\lean")
      }
    }
  }

  $localPackages = Join-Path $project ".lake\packages"
  if (Test-Path -LiteralPath $localPackages) {
    Get-ChildItem -LiteralPath $localPackages -Directory | ForEach-Object {
      Add-LeanRoot (Join-Path $_.FullName ".lake\build\lib\lean")
    }
  }

  if ($packageRoots.Count -eq 0) {
    throw "No compiled Lean package roots found. Run lake update/build first or pass -MathlibCacheRoot."
  }

  $mathlibModule = "Mathlib\Analysis\Complex\Exponential.olean"
  $mathlibRoot = $packageRoots | Where-Object {
    Test-Path -LiteralPath (Join-Path $_ $mathlibModule)
  } | Select-Object -First 1
  if ($null -eq $mathlibRoot) {
    throw "Mathlib v4.31.0 olean cache is missing. Build the locked Mathlib package, then rerun replay-clean.ps1."
  }

  $manifest = Get-Content -LiteralPath (Join-Path $project "lake-manifest.json") -Raw | ConvertFrom-Json
  $lockedMathlib = $manifest.packages | Where-Object { $_.name -eq "mathlib" } | Select-Object -First 1
  $mathlibSource = Join-Path $project ".lake\packages\mathlib"
  if ($null -ne $lockedMathlib -and (Test-Path -LiteralPath (Join-Path $mathlibSource ".git"))) {
    $actualRevision = (& git -C $mathlibSource rev-parse HEAD).Trim()
    if ($LASTEXITCODE -ne 0 -or $actualRevision -ne $lockedMathlib.rev) {
      throw "Mathlib source revision does not match lake-manifest.json. Expected $($lockedMathlib.rev), got $actualRevision."
    }
  }

  if ([string]::IsNullOrWhiteSpace($OutputDirectory)) {
    $stamp = Get-Date -Format "yyyyMMdd-HHmmss"
    $OutputDirectory = Join-Path $project ("clean-replay-" + $stamp)
  } elseif (-not [System.IO.Path]::IsPathRooted($OutputDirectory)) {
    $OutputDirectory = Join-Path $project $OutputDirectory
  }
  New-Item -ItemType Directory -Force -Path $OutputDirectory | Out-Null

  $env:LEAN_PATH = ((@($OutputDirectory) + @($packageRoots)) -join ";")
  $leanArgs = @("-j", "1", "-DautoImplicit=false", "-DwarningAsError=true")

  & lean @leanArgs Passive.lean -o (Join-Path $OutputDirectory "Passive.olean")
  if ($LASTEXITCODE -ne 0) { throw "Passive.lean clean replay failed with exit code $LASTEXITCODE" }

  $moduleDir = Join-Path $OutputDirectory "Passive"
  New-Item -ItemType Directory -Force -Path $moduleDir | Out-Null
  $modules = @(
    "Division", "Heat", "Kernel", "Support", "Transfer", "Annihilator",
    "Packets", "Cutoff", "Collar", "JetIntegral", "PacketCalculus", "Density",
    "Runge", "PhysData", "PhysGeometry", "PhysRegular", "PhysPole", "PhysAverage",
    "PhysRadiation", "PhysDrive", "PhysRig", "PhysRepair", "PhysJoin", "PhysAttain",
    "PhysAssemble", "RadialRaw", "RadialODE", "RadialAvg", "RadialScale", "RadialLog",
    "Radial", "SphereMeasure", "SphereCalculus", "SphereAngular", "SphereFlux", "SphereMass",
    "SphereBoundary", "SphereLayer", "Sphere", "ProfileBasics", "ProfilePhase", "ProfileDecay",
    "ProfileGrid", "ProfileRows", "Profile", "OpticsKernel", "Optics", "TraceAmplitudes",
    "TraceGeometry", "Trace", "WeakDriver", "WeakDefect", "WeakCloud", "WeakFocus",
    "WeakRaw", "InteriorProbe", "Interior", "Finish", "Synthesis", "Shield",
    "Energy", "Current", "Conservation", "ExteriorCurrent", "Closure", "SphericalMeans",
    "Shell", "RadialCurrent", "LocalControl", "FluxGap", "ExteriorGeometry", "RadialMoments",
    "WeightedDensity", "ExteriorPropagation", "RelData", "GreenTest", "FarSlope", "GreenAnnulus",
    "PinMass", "FarTests", "FarPair", "PoleValue", "OuterFunctional", "OuterRunge",
    "FarPlane", "OuterLimits", "OuterConclusion", "Rellich", "Paired", "DualKernel",
    "KernelRange", "SelfKernel", "TraceSpace", "SingleField", "MirrorPoint", "MirrorValue",
    "AnnihilatorField", "MirrorSlope", "JumpLimit", "TraceProblem", "Dirichlet", "CompactLayer",
    "SourceLayer", "FarEnvelope", "RapidFields", "BoundedResponse", "FixedDriver", "DistantFields",
    "ArrayCoupling", "Coupled", "InnerWitness", "InnerPacket", "PacketControl", "Filled",
    "LocalData", "Screened", "InteriorGreen", "SplitLocal", "Cavity", "HoleRadius",
    "ShellTest", "ExactShell", "TurningPoint", "Standing", "Minimum", "PositiveFill",
    "Dilation", "FirstJetGap", "SharpThreshold", "PhysicalGap", "MovingOrigin", "MovingBalls",
    "Movable", "SplitArrays", "MovingUnion", "PrescribedScale", "BallSpacing", "OutsideScreen",
    "TestExtension", "AngularMultiplier", "BallSignal", "SignalProfile", "ScaledPole", "SensorCloud",
    "SoloTrial", "SoloControl", "IndependentBalls", "SizeArray", "RigidLayer", "SizeBudget",
    "SizeRemote", "FamilyBudget", "MovingProfile", "AddBalls", "PhaseControl", "FamilyRunge",
    "CompatibleJets", "Variation", "SampleSection", "EqualCoupling", "CommonSynthesis", "CommonAdditions",
    "Experiments", "BFBrouwer", "ExactSamples", "PointSamples", "FirstSamples", "TranslatedShell"
  )
  $found = @(Get-ChildItem -LiteralPath "Passive" -Recurse -File -Filter '*.lean' | ForEach-Object BaseName)
  if (Compare-Object -ReferenceObject $modules -DifferenceObject $found) {
    throw "Clean replay module list and sources disagree"
  }
  foreach ($name in $modules) {
    Write-Output "Compiling Passive.$name"
    & lean @leanArgs "Passive/$name.lean" -o (Join-Path $moduleDir "$name.olean")
    if ($LASTEXITCODE -ne 0) { throw "Clean replay failed on Passive.$name with exit code $LASTEXITCODE" }
  }

  $auditLog = Join-Path $OutputDirectory "Audit.txt"
  & lean @leanArgs Audit.lean -o (Join-Path $OutputDirectory "Audit.olean") 2>&1 | Tee-Object -FilePath $auditLog
  if ($LASTEXITCODE -ne 0) { throw "Audit.lean clean replay failed with exit code $LASTEXITCODE" }

  & "$project/check-audit.ps1" -LogText (Get-Content -Raw -LiteralPath $auditLog)

  $passiveSize = (Get-Item -LiteralPath (Join-Path $OutputDirectory "Passive.olean")).Length
  Write-Output ("PASS: single-thread clean replay, audit, and source scan; Passive.olean bytes=" + $passiveSize)
  Write-Output ("LEAN_PATH roots=" + $packageRoots.Count)
  Write-Output ("output=" + $OutputDirectory)
} finally {
  $env:LEAN_PATH = $oldLeanPath
  Pop-Location
}
