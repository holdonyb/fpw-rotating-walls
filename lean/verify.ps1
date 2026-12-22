param(
  [ValidateRange(1,64)][int]$Threads = 2,
  [switch]$NoBuild
)
$ErrorActionPreference = 'Stop'
$previousPath = $env:LEAN_PATH
$previousThreads = $env:LEAN_NUM_THREADS
$previousPanic = $env:LEAN_ABORT_ON_PANIC
Push-Location -LiteralPath $PSScriptRoot
try {
  $env:LEAN_PATH = ''
  $env:LEAN_NUM_THREADS = "$Threads"
  $env:LEAN_ABORT_ON_PANIC = '1'
  $record = Join-Path $PSScriptRoot ('record/run-' + (Get-Date -Format 'yyyyMMddHHmmssfff'))
  New-Item -ItemType Directory -Path $record | Out-Null
  Write-Output "Logs at $record"
  function Invoke-RotatingLake([string]$Name, [string[]]$Options) {
    $log = Join-Path $record "$Name.log"
    Write-Output "lake $($Options -join ' ')"
    & lake @Options *> $log
    $ec = $LASTEXITCODE
    if ($ec -ne 0) {
      Get-Content -LiteralPath $log -Tail 36 | Write-Output
      throw "Step $Name returned $ec"
    }
    if (Select-String -LiteralPath $log -SimpleMatch 'sorryAx' -Quiet) {
      throw "Unexpected sorryAx in $Name"
    }
    Get-Content -LiteralPath $log -Tail 3 | Write-Output
  }
  function Confirm-RotatingLine([string]$Name, [string]$Pattern) {
    if (-not (Select-String -LiteralPath (Join-Path $record "$Name.log") -Pattern $Pattern -Quiet)) {
      throw "Missing check in $Name"
    }
  }
  $planar = Get-Content 'planar-sources.json' -Raw | ConvertFrom-Json
  $files = @($planar.files.PSObject.Properties)
  if ($files.Count -ne 154) {throw 'Invalid planar source inventory'}
  foreach ($file in $files) {
    if ((Get-FileHash -Algorithm SHA256 -LiteralPath $file.Name).Hash -ne $file.Value) {
      throw "Planar source mismatch in $($file.Name)"
    }
  }
  Invoke-RotatingLake 'version' @('env','lean','--version')
  $targets = @('build','FPW','Rotating','Exterior','Checked','Joint','Independent')
  $strict = @('--no-cache','--no-ansi','--wfail')
  if (-not $NoBuild) {
    Invoke-RotatingLake 'build' ($strict + $targets)
  }
  Invoke-RotatingLake 'trace' ($strict + @('--no-build') + $targets)
  $check = @('env','lean','-DautoImplicit=false','-DwarningAsError=true')
  foreach ($name in @('Audit','Regression','CheckAnswer','CheckPlanar','CheckCombined','Match','Review')) {
    $file = "$name.lean"
    $opts = @()
    if ($name -in @('CheckPlanar','CheckCombined')) {
      $opts = @('--root=../bridge')
      $file = "../bridge/$file"
    }
    if ($name -in @('Match','Review')) {
      $opts = @('--root=check')
      $file = "check/$file"
    }
    Invoke-RotatingLake $name ($check + $opts + @($file))
  }
  Invoke-RotatingLake 'Examples' ($check + @('--root=../tests','../tests/Examples.lean'))
  Confirm-RotatingLine 'Examples' "^'ScatteringTest\.rejected' depends on axioms: \[propext, Classical\.choice, Quot\.sound\]$"
  Confirm-RotatingLine 'Audit' '^CHECKED modules=275 theorem_declarations=3789$'
  Confirm-RotatingLine 'CheckPlanar' '^CHECKED modules=472 theorem_declarations=9323$'
  Confirm-RotatingLine 'Review' '^SUPPLEMENT modules=3 theorem_declarations=14$'
  foreach ($name in 'CheckAnswer','CheckCombined','Review') {
    Confirm-RotatingLine $name "^'Rotating\.all_dimensions' depends on axioms: \[propext, Classical\.choice, Quot\.sound\]$"
  }
  foreach ($name in 'Match','Review') {
    Confirm-RotatingLine $name "^'ScatteringTest\.rejected' depends on axioms: \[propext, Classical\.choice, Quot\.sound\]$"
  }
  foreach ($name in 'AllDimensions','Match','Review') {
    Invoke-RotatingLake "kernel-$name" @('env','leanchecker','-v',$name)
    Confirm-RotatingLine "kernel-$name" "^replaying $name$"
  }
  foreach ($name in 'AllDimensions','Review') {
    Invoke-RotatingLake "fresh-$name" @('env','leanchecker','--fresh','-v',$name)
    Confirm-RotatingLine "fresh-$name" "^replaying $name with --fresh$"
  }
  'ROTATING_VERIFICATION_PASS' | Set-Content -LiteralPath (Join-Path $record 'PASS.txt') -Encoding ascii
  Write-Output 'ROTATING_VERIFICATION_PASS'
} finally {
  $env:LEAN_PATH = $previousPath
  $env:LEAN_NUM_THREADS = $previousThreads
  $env:LEAN_ABORT_ON_PANIC = $previousPanic
  Pop-Location
}
