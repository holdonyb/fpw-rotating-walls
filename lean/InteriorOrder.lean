import InteriorCut
noncomputable section
namespace Rotating.Energy.Interior
open Set Filter Topology MeasureTheory TemperedDistribution FourierTransform Coordinates
open scoped SchwartzMap Real Laplacian LineDeriv
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096

variable {V : Set Plane} {a : Smooth}

def Inside (V : Set Plane) (a : Smooth) := HasCompactSupport ⇑a ∧ tsupport ⇑a ⊆ V

theorem Inside.mono {b : Smooth} (ha : Inside V a) (h : tsupport ⇑b ⊆ tsupport ⇑a) :
    Inside V b :=
  ⟨IsCompact.of_isClosed_subset ha.1 (isClosed_tsupport _) h,h.trans ha.2⟩

theorem Inside.der (ha : Inside V a) (i : Fin 2) : Inside V (diff i a) := by
  apply ha.mono
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hn
  apply hx
  simp [diff_apply,partialD,(zero_away hn).fderiv_eq]

theorem Inside.lapl (ha : Inside V a) : Inside V (Δ a) := by
  apply ha.mono
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hn
  apply hx
  rw [lap_apply,nearby_lap (zero_away hn)]
  simp [lap]

def LocalEquation (V : Set Plane) (u : DistField) :=
  ∀ a, Inside V a → ∃ b, Inside V b ∧ ∃ g : Smooth, localize a (Δ u) = localize b u + g

theorem bootstrap {u : Square} (h : LocalEquation V u) (k : ℕ) :
    ∀ a, Inside V a → MemSobolev (k:ℝ) 2 (localize a u) := by
  induction k with
  | zero =>
    intro a _
    rw [Nat.cast_zero]
    exact base a u
  | succ k ih =>
    intro a ha
    rw [Nat.cast_succ]
    apply gain (ih a ha)
    obtain ⟨b,hb,g,he⟩ := h a ha
    rw [localize_lap,he]
    apply MemSobolev.add
    · exact (((ih b hb).add g.memSobolev).sub (ih _ ha.lapl)).mono (by linarith)
    exact MemSobolev.smul _ (((ih _ (ha.der 0)).lineDerivOp).add
      (ih _ (ha.der 1)).lineDerivOp)

theorem all_orders {u : Square} (h : LocalEquation V u) (ha : Inside V a) (s : ℝ) :
    MemSobolev s 2 (localize a u) := by
  obtain ⟨k,hk⟩ := exists_nat_gt s
  exact (bootstrap h k a ha).mono hk.le

end Rotating.Energy.Interior
#print axioms Rotating.Energy.Interior.all_orders
