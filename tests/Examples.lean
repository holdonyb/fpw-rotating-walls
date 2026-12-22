import Match

/-! Semantic checks on concrete inputs, excluded degeneracies, and far fields. -/
noncomputable section
namespace ScatteringTest
open Metric Filter Set
variable {n : ℕ} {k : ℝ} {d : Direction n}

def first : Direction 3 := ⟨EuclideanSpace.single 0 1, by simp⟩

example : ¬ uniqueness 1 first := rejected (by decide) 1 one_pos first

example : ∃ D E s F, obstacle D ∧ obstacle E ∧ D ⊂ E ∧ closure D ⊂ closure E ∧
    soundSoft 1 first D s F ∧ soundSoft 1 first E s F :=
  matched 3 (by decide) 1 one_pos first

example (x : Space n) : ‖incident k d x‖ = 1 := by
  unfold incident
  rw [mul_assoc,← Complex.ofReal_mul,mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

example : ¬ obstacle (∅ : Set (Space n)) := fun h => not_nonempty_empty h.1

example (D : Set (Space n)) : ¬ closure D ⊂ closure D :=
  fun h => h.2 Subset.rfl

example {s : Space n → ℂ} {F G : Direction n → ℂ}
    (hf : profile k s F) (hg : profile k s G) : F = G := by
  funext e
  exact tendsto_nhds_unique (hf.2.tendsto_at e) (hg.2.tendsto_at e)

end ScatteringTest
#print axioms ScatteringTest.rejected
