import Match
import FPW
import PlanarField
import TracePull
import PlanarUnique
import SolvedFamily
import FlatIdentify
import ShapeCut
import SiteCopy
import WarpIdentify
import AllDimensions
import SmallDevice
import ChartCollars
import FlatState
import CurveField
import LogCollar
import CurveSmooth

/-! A single root whose fresh replay also covers the auxiliary test modules. -/
open Lean Elab Command

example : Rotating.answer := Rotating.all_dimensions
example : ScatteringTest.counterexamples := ScatteringTest.matched

run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked := 0
  let mut thms := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    unless m == `Neutral || m == `Match || m == `FPW do continue
    checked := checked + 1
    for c in data.constants do
      if c.isAxiom || c.isUnsafe then throwError "rejected {c.name}"
      if c.isTheorem then thms := thms + 1
      for a in (← collectAxioms c.name) do
        unless allowed.contains a do throwError "unexpected {a} for {c.name}"
  unless checked == 3 do throwError "expected three supplementary modules"
  logInfo m!"SUPPLEMENT modules={checked} theorem_declarations={thms}"

#print axioms Rotating.all_dimensions
#print axioms Rotating.refute_unique
#print axioms ScatteringTest.matched
#print axioms ScatteringTest.rejected
