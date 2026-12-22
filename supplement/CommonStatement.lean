import Neutral

/-! The fixed count is chosen before the dimension and the illumination. -/
noncomputable section
namespace ScatteringTest
open Set Metric
variable {n : ℕ}

def partOfObstacle (V : Set (Space n)) : Prop :=
  IsOpen V ∧ IsConnected V ∧ Bornology.IsBounded V ∧ smoothWall V ∧
    Nonempty (V ≃ₜ (ball (0 : Space 2) 1 × Direction (n-1)))

/-- In each experiment replace just H by O. The whole closed inner
component fits strictly inside O. All m other components are identical. -/
def commonComponents : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ n : ℕ, 3 ≤ n → ∀ k : ℝ, 0 < k → ∀ d : Direction n,
    ∃ (H O : Set (Space n)) (P : Fin m → Set (Space n))
        (s : Space n → ℂ) (F : Direction n → ℂ),
      let D := H ∪ ⋃ i, P i
      let E := O ∪ ⋃ i, P i
      partOfObstacle H ∧ partOfObstacle O ∧ closure H ⊂ O ∧
      (∀ i, partOfObstacle (P i)) ∧
      (∀ i, Disjoint (closure H) (closure (P i)) ∧
        Disjoint (closure O) (closure (P i))) ∧
      Pairwise (fun i j => Disjoint (closure (P i)) (closure (P j))) ∧
      (⋃ i, P i).Nonempty ∧ obstacle D ∧ obstacle E ∧ D ⊂ E ∧ closure D ⊂ closure E ∧
      soundSoft k d D s F ∧ soundSoft k d E s F

end ScatteringTest
