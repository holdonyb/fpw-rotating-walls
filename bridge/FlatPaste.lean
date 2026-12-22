import FlatCompare

noncomputable section
namespace Rotating.Energy.PlaneTransfer
open MeasureTheory Set Filter Topology Metric FPW
open scoped Real
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096

variable {D : Set ℂ} {v s t F : Field} {a b c : ℝ}

theorem local_compare (hD : IsOpen D) (hcon : IsPreconnected (exterior D))
    (ha : 0 < a) (hac : a < c) (hcb : c < b)
    (hout : ∀ z, a ≤ ‖z‖ → z ∈ exterior D)
    (hv : Helmholtz 1 v (exterior D ∩ ball 0 b))
    (htr : ∀ z ∈ Dᶜ, ‖z‖ < b → ContinuousWithinAt v Dᶜ z)
    (hw : ∀ z ∈ frontier D, v z = 0)
    (hs : Helmholtz 1 s {z | a < ‖z‖}) (ho : Sommerfeld 1 s)
    (he : ∀ z, a < ‖z‖ → ‖z‖ < b → v z = FPW.total 1 1 s z)
    (ht : Solution 1 1 D t F) :
    ∀ z ∈ Dᶜ, ‖z‖ < b → v z = FPW.total 1 1 t z := by
  let f := fun z => if ‖z‖ ≤ c then v z - planeWave 1 1 z else s z
  let H := FPW.total 1 1 f
  have h1 : EqOn H v (ball 0 b) := by
    intro z hz
    by_cases h : ‖z‖ ≤ c
    · simp [H,FPW.total,f,h]
    exact (congrArg (planeWave 1 1 z + ·) (if_neg h)).trans
      (he z (hac.trans (lt_of_not_ge h)) (mem_ball_zero_iff.mp hz)).symm
  let S := {z : ℂ | a < ‖z‖}
  have op : IsOpen S := isOpen_lt continuous_const continuous_norm
  have h2 : EqOn H (FPW.total 1 1 s) S := by
    intro z hz
    by_cases h : ‖z‖ ≤ c
    · exact (h1 (mem_ball_zero_iff.mpr (h.trans_lt hcb))).trans (he z hz (h.trans_lt hcb))
    simp [H,FPW.total,f,h]
  have h3 : Helmholtz 1 H S :=
    ((planeWave_helmholtz 1 (norm_one : ‖(1:ℂ)‖ = 1) S).add hs op).congr op h2.symm
  have h4 : Helmholtz 1 H (exterior D ∩ ball 0 b) :=
    hv.congr ((exterior_open D).inter isOpen_ball) (h1.mono inter_subset_right).symm
  have hH : Helmholtz 1 H (exterior D) := by
    constructor
    · intro z hz
      by_cases hx : a < ‖z‖
      · exact (h3.1.contDiffAt (op.mem_nhds hx)).contDiffWithinAt
      exact (h4.1.contDiffAt (((exterior_open D).inter isOpen_ball).mem_nhds
        ⟨hz,mem_ball_zero_iff.mpr ((le_of_not_gt hx).trans_lt (hac.trans hcb))⟩)).contDiffWithinAt
    intro z hz
    by_cases hx : a < ‖z‖
    · exact h3.2 z hx
    exact h4.2 z ⟨hz,mem_ball_zero_iff.mpr ((le_of_not_gt hx).trans_lt (hac.trans hcb))⟩
  have hc : ContinuousOn H Dᶜ := by
    intro z hz
    by_cases hx : a < ‖z‖
    · exact (h3.1.contDiffAt (op.mem_nhds hx)).continuousAt.continuousWithinAt
    have hm := (le_of_not_gt hx).trans_lt (hac.trans hcb)
    have heq := h1.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hm))
    exact (htr z hz hm).congr_of_eventuallyEq (heq.filter_mono nhdsWithin_le_nhds) heq.eq_of_nhds
  have hw' (z : ℂ) (hz : z ∈ frontier D) : H z = 0 := by
    have hm : ‖z‖ < a := lt_of_not_ge fun h => hout _ h hz.1
    exact (h1 (mem_ball_zero_iff.mpr (hm.trans (hac.trans hcb)))).trans (hw z hz)
  have hrad : Sommerfeld 1 f := by
    intro ε hε
    obtain ⟨R,hR,h⟩ := ho ε hε
    refine ⟨max R b,hR.trans_le (le_max_left _ _),fun r hr e hh => ?_⟩
    have hr' := (le_max_left _ _).trans hr
    have hm : c < ‖(r:ℂ)*e‖ := by
      rw [norm_mul,hh,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hR.trans_le hr')]
      exact hcb.trans_le ((le_max_right _ _).trans hr)
    have hn : f =ᶠ[𝓝 ((r:ℂ)*e)] s := by
      filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hm)] with z hz
      exact if_neg (not_le.mpr hz)
    rw [hn.fderiv_eq,hn.eq_of_nhds]
    exact h _ hr' _ hh
  have hi := compare hD hcon ha hout hH hc hw' hrad ht
  exact fun z hz hb => (h1 (mem_ball_zero_iff.mpr hb)).symm.trans (hi hz)

end Rotating.Energy.PlaneTransfer
#print axioms Rotating.Energy.PlaneTransfer.local_compare
