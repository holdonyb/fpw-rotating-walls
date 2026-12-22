import ShapeJet

noncomputable section
namespace Rotating.Shape
open Set Filter Topology Metric FPW FPW.ModeBanach FPW.WarpCylinder FPW.CenterParameters
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096

def ringSet : Set ℂ := {z | a ≤ ‖z‖ ∧ ‖z‖ ≤ baseRadius}
def Q (k : ℕ) (z : ℂ) : Reader := J k (Complex.log (z/(a:ℂ)))
def linear (z : ℂ) := z⁻¹ • Q 1 z
def dQ (z : ℂ) : ℂ →L[ℝ] Reader :=
  (ContinuousLinearMap.lsmul ℝ ℂ (E := Reader)).flip (linear z)

variable {z w : ℂ} {k : ℕ}

theorem ring_closed : IsClosed ringSet :=
  (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)

theorem ring_ne (h : z ∈ ringSet) : z ≠ 0 := norm_pos_iff.mp (ha.trans_le h.1)

theorem in_strip (hz : z ∈ ringSet) (he : Complex.exp w = z/(a:ℂ)) :
    w ∈ strip T := by
  have he' : Real.exp w.re = ‖z‖ / a := by
    rw [← Complex.norm_exp,he,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
  have h₁ := hz.1
  have h₂ : ‖z‖ ≤ a * Real.exp T := hz.2
  constructor
  · exact Real.one_le_exp_iff.mp (he'.trans_ge (one_le_div ha |>.mpr h₁))
  · rw [← Real.exp_le_exp,he',div_le_iff₀ ha,mul_comm]
    exact h₂

theorem Q_at (hz : z ∈ ringSet) (hk : k ≤ 2) (he : Complex.exp w = z/(a:ℂ)) :
    Q k z = J k w := by
  have h := Complex.exp_log (div_ne_zero (ring_ne hz) (Complex.ofReal_ne_zero.mpr ha.ne'))
  exact period_J (in_strip hz h) (in_strip hz he) hk (h.trans he.symm)

def branch (z w : ℂ) := Complex.log (w/z) + Complex.log (z/(a:ℂ))

theorem branch_exp (hz : z ∈ ringSet) (hw : w ∈ ringSet) :
    Complex.exp (branch z w) = w/(a:ℂ) := by
  unfold branch
  rw [Complex.exp_add,Complex.exp_log (div_ne_zero (ring_ne hw) (ring_ne hz)),
    Complex.exp_log (div_ne_zero (ring_ne hz) (Complex.ofReal_ne_zero.mpr ha.ne'))]
  exact div_mul_div_cancel₀ (ring_ne hz)

theorem branch_deriv (hz : z ∈ ringSet) :
    HasDerivAt (branch z) z⁻¹ z := by
  have h : z/z ∈ Complex.slitPlane := by rw [div_self (ring_ne hz)]; exact Complex.one_mem_slitPlane
  have H := ((Complex.hasDerivAt_log h).comp (h := fun r => r/z) z ((hasDerivAt_id' z).div_const z)).add_const
    (Complex.log (z/(a:ℂ)))
  simpa only [branch,Function.comp_def,div_self (ring_ne hz),inv_one,one_mul,one_div] using! H

theorem Q_cont (hk : k+1 ≤ 2) : ContinuousOn (Q k) ringSet := by
  intro z hz
  have hm : MapsTo (branch z) ringSet (strip T) :=
    fun _ hw => in_strip hw (branch_exp hz hw)
  have h := (J_cont hk (branch z z) (hm hz)).comp (branch_deriv hz).continuousAt.continuousWithinAt hm
  have he : EqOn (Q k) (J k ∘ branch z) ringSet :=
    fun _ hw => Q_at hw (by omega) (branch_exp hz hw)
  exact h.congr he (he hz)

theorem dQ_cont : ContinuousOn dQ ringSet := by
  have hi : ContinuousOn (fun z : ℂ => z⁻¹) ringSet :=
    continuousOn_id.inv₀ (fun _ hz => ring_ne hz)
  exact (ContinuousLinearMap.lsmul ℝ ℂ (E := Reader)).flip.continuous.comp_continuousOn
    (hi.smul (Q_cont (by decide : 1+1 ≤ 2)))

theorem Q_deriv (hz : z ∈ ringSet) : HasFDerivWithinAt (Q 0) (dQ z) ringSet z := by
  have hm : MapsTo (branch z) ringSet (strip T) :=
    fun _ hw => in_strip hw (branch_exp hz hw)
  have h := (J_deriv (hm hz)).scomp z (branch_deriv hz).hasDerivWithinAt hm
  have he : EqOn (Q 0) (J 0 ∘ branch z) ringSet :=
    fun _ hw => Q_at hw (by decide) (branch_exp hz hw)
  have h' : HasDerivWithinAt (Q 0) (linear z) ringSet z := by
    unfold linear
    rw [Q_at hz (by decide : 1 ≤ 2) (branch_exp hz hz)]
    exact h.congr he (he hz)
  exact h'.hasFDerivWithinAt.restrictScalars ℝ

end Rotating.Shape
#print axioms Rotating.Shape.Q_deriv
