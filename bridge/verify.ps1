param(
  [Parameter(Mandatory)][string]$PlanarProject,
  [switch]$Isolated,
  [switch]$OrdinaryOnly
)
$ErrorActionPreference = 'Stop'
$planar = (Resolve-Path -LiteralPath $PlanarProject).Path
$project = (Resolve-Path -LiteralPath (Join-Path $PSScriptRoot '../lean')).Path
$build = if ($Isolated) { '.lake/final' } else { '.lake/build/lib/lean' }
$high = Join-Path $project $build
$low = Join-Path $planar '.lake/build/lib/lean'
$out = Join-Path $project '.lake/bridge'
$previous = $env:LEAN_PATH
$threads = $env:LEAN_NUM_THREADS
function Invoke-BridgeLean([string[]]$Arguments) {
  & lean @Arguments
  if ($LASTEXITCODE -ne 0) { throw "lean $Arguments returned $LASTEXITCODE" }
}
function Invoke-BridgeReplay([string[]]$Arguments) {
  & leanchecker @Arguments
  if ($LASTEXITCODE -ne 0) { throw "leanchecker $Arguments returned $LASTEXITCODE" }
}
Push-Location $project
try {
  foreach ($required in (Join-Path $low 'FPW/Counterexample.olean'),
      (Join-Path $high 'ChartCollars.olean'),(Join-Path $high 'FlatState.olean'),(Join-Path $high 'CurveField.olean'),(Join-Path $high 'LogCollar.olean'),(Join-Path $high 'CurveSmooth.olean'),(Join-Path $high 'Mollify.olean'),
      (Join-Path $high 'CircleBalance.olean'),(Join-Path $high 'TracePull.olean'),(Join-Path $high 'RellichCircle.olean'),(Join-Path $high 'FeedbackArray.olean')) {
    if (-not (Test-Path -LiteralPath $required -PathType Leaf)) {
      throw "Missing compiled input $required"
    }
  }
  foreach ($file in Get-ChildItem -LiteralPath (Join-Path $project 'FPW') -Filter '*.lean') {
    $source = Join-Path $planar ('FPW/' + $file.Name)
    if ((Get-FileHash -LiteralPath $source).Hash -ne (Get-FileHash -LiteralPath $file.FullName).Hash) {
      throw "Different shared source $source"
    }
  }
  New-Item -ItemType Directory -Force -Path $out | Out-Null
  $packages = Get-ChildItem -LiteralPath (Join-Path $planar '.lake/packages') -Directory
  $env:LEAN_PATH = (@($out,$low,$high) + @($packages | ForEach-Object {
    Join-Path $_.FullName '.lake/build/lib/lean'
  })) -join [IO.Path]::PathSeparator
  $env:LEAN_NUM_THREADS = '3'
  $opts = @('--root=../bridge','-DautoImplicit=false','-DwarningAsError=true')
  $names = @('PlanarArray','PlanarLift','PlanarSlope','PlanarMatch','PlanarField','PlanarUnique','PlaneTransfer','OuterZero','WeakContinue','WeakUnique','SolvedFamily','FlatUnique','FlatCompare','FlatPaste','FlatOuter','FlatIdentify','SmallDevice','ShapeJet','ShapeLog','ShapeReflection','ShapeBand','ShapeCut','ShapeBody','ShapeAct','ShapeHome','ShapeCoeff','ShapeSite','SitePhysical','SiteFlat','SiteSolve','SiteChange','SiteForm','SiteCompare','SiteFields','SiteCopy','WarpSurface','WarpPoints','WarpLayout','WarpClear','WarpInstall','WarpTube','WarpCover','WarpAgree','WarpBodies','WarpProfile','WarpProfiles','WarpRealizes','WarpIdentify','SpectralRead','SpectralMean','SpectralHeight','SpectralShape','SpectralPotential','SpectralEnd','SpectralCut','ArenaInputs','ArenaLive','ArenaTrace','ArenaChart','ArenaSpin','ArenaPhysical','ArenaFlat','ArenaMatch','AllDimensions')
  foreach ($name in $names) {
    Invoke-BridgeLean ($opts + @('-o',"$out/$name.olean","../bridge/$name.lean"))
  }
  Invoke-BridgeLean ($opts + @('../bridge/CheckPlanar.lean'))
  foreach ($name in $names) { Invoke-BridgeReplay @('-v',$name) }
  if (-not $OrdinaryOnly) {
    Invoke-BridgeReplay @('--fresh','-v','PlanarField')
    Invoke-BridgeReplay @('--fresh','-v','PlanarUnique')
    Invoke-BridgeReplay @('--fresh','-v','SolvedFamily')
    Invoke-BridgeReplay @('--fresh','-v','FlatIdentify')
    Invoke-BridgeReplay @('--fresh','-v','ShapeCut')
    Invoke-BridgeReplay @('--fresh','-v','SiteCopy')
    Invoke-BridgeReplay @('--fresh','-v','WarpIdentify')
    Invoke-BridgeReplay @('--fresh','-v','AllDimensions')
  }
  Invoke-BridgeLean ($opts + @('../bridge/CheckCombined.lean'))
} finally {
  $env:LEAN_PATH = $previous
  $env:LEAN_NUM_THREADS = $threads
  Pop-Location
}
