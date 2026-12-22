import MeridianReturn

noncomputable section
namespace Rotating.Weak
open Metric Set MeasureTheory Topology
open scoped RealInnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [TopologicalSpace.SeparableSpace V]

/-- In the unit ball use the full H¹ inner product, so a resonance for
a ball of radius r corresponds to the multiplier 1 + r². -/
theorem avoid_radius (m : V →L[ℝ] Dual V) (sym : ∀ v w, m v w = m w v) (R : ℝ) :
    ∃ r > max R 0, ∀ v, (∀ w, inner ℝ v w = (1+r^2)*m v w) → v = 0 := by
  classical
  by_contra! h
  let A := Ioi (max R 0)
  have ht (r : ℝ) (hr : r ∈ A) :
      ∃ v : V, ‖v‖ = 1 ∧ ∀ w, inner ℝ v w = (1+r^2) * m v w := by
    obtain ⟨v,hv,h0⟩ := h r hr
    refine ⟨‖v‖⁻¹ • v,norm_smul_inv_norm h0,fun w => ?_⟩
    rw [real_inner_smul_left,hv,map_smul,smul_apply,smul_eq_mul]
    ring
  choose! u hu he using ht
  have hd : A.PairwiseDisjoint (fun r => ball (u r) (1/2)) := by
    intro r hr s hs hne
    have hp : 0 < r := (le_max_right R 0).trans_lt hr
    have hq : 0 < s := (le_max_right R 0).trans_lt hs
    have h1 := he r hr (u s)
    have h2 := he s hs (u r)
    rw [real_inner_comm,sym] at h2
    have hn : 1+r^2 ≠ 1+s^2 := by
      intro heq
      apply hne
      nlinarith
    have h0 : m (u r) (u s) = 0 :=
      (mul_eq_zero.mp (show (1+r^2-(1+s^2)) * m (u r) (u s) = 0 by
        rw [sub_mul,← h1,← h2,sub_self])).resolve_left (sub_ne_zero.mpr hn)
    rw [h0,mul_zero] at h1
    have hg := norm_sub_sq_real (u r) (u s)
    rw [hu r hr,hu s hs,h1,← dist_eq_norm] at hg
    apply disjoint_left.mpr
    intro x hx hy
    have h3 : dist (u r) x < 1/2 := by rw [dist_comm];exact hx
    have h4 : dist x (u s) < 1/2 := hy
    nlinarith [dist_triangle (u r) x (u s),dist_nonneg (x := u r) (y := u s)]
  have hc := hd.countable_of_isOpen (fun _ _ => isOpen_ball)
    (fun _ _ => ⟨_,mem_ball_self (by norm_num)⟩)
  have hz := hc.measure_zero (volume : Measure ℝ)
  simp [A,Real.volume_Ioi] at hz

end Rotating.Weak
#print axioms Rotating.Weak.avoid_radius
