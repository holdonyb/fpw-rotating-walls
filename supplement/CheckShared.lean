import Review
import Labelled

/-! The auxiliary terms are excluded from the original theorem's audit counts. -/
open Lean Elab Command

example : Rotating.answer := Rotating.all_dimensions
example : ScatteringTest.counterexamples := ScatteringTest.matched
example : ScatteringTest.commonComponents := ScatteringTest.with_shared_components

run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked := 0
  let mut thms := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    unless m == `CommonStatement || m == `Shared || m == `Labelled do continue
    checked := checked + 1
    logInfo m!"MODULE {m}"
    for c in data.constants do
      if c.isAxiom || c.isUnsafe then throwError "rejected {c.name}"
      if c.isTheorem then thms := thms + 1
      for a in (← collectAxioms c.name) do
        unless allowed.contains a do throwError "unexpected {a} for {c.name}"
  unless checked == 3 do throwError "expected three modules"
  logInfo m!"SHARED modules={checked} theorem_declarations={thms}"

#print axioms Rotating.all_dimensions
#print axioms ScatteringTest.matched
#print axioms ScatteringTest.rejected
#print axioms Rotating.fixed_count
#print axioms ScatteringTest.with_shared_components
