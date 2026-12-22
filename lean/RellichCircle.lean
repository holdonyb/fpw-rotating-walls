import RellichMode
import MiddleField
noncomputable section
namespace Rotating.RellichMode
open Filter Topology Set MeasureTheory Circle AddCircle
open scoped RealInnerProductSpace Real
local instance : Fact (0 < (2:ℝ)*π) := ⟨by positivity⟩
abbrev AngleL2 := Lp ℂ 2 (haarAddCircle (T := 2*π))
set_option maxHeartbeats 1200000

def read (f : C(LogTheta,ℂ)) : AngleL2 := ContinuousMap.toLp 2 haarAddCircle ℝ f

theorem read_eq (f : C(LogTheta,ℂ)) : ⇑(read f) =ᵐ[haarAddCircle] ⇑f :=
  ContinuousMap.coeFn_toLp _ _

theorem read_coeff {f : ℝ → ℂ} {F : C(LogTheta,ℂ)} (h : ∀ t : ℝ, F t = f t) (n : ℤ) :
    fourierBasis.repr (read F) n = mean n f := by
  rw [fourierBasis_repr,mean_eq_fourierCoeff (Z := F) h]
  apply integral_congr_ae
  filter_upwards [read_eq F] with t ht
  rw [ht]

theorem parseval (f g : ℝ → ℂ) (hf : Continuous f) (hg : Continuous g)
    (pf : Function.Periodic f (2*π)) (pg : Function.Periodic g (2*π))
    (hz : (∫ t in (0:ℝ)..2*π, ⟪g t,Complex.I * f t⟫) = 0) :
    HasSum (fun n => ⟪mean n g,Complex.I * mean n f⟫) 0 := by
  obtain ⟨G,hG⟩ := trace_of_periodic hg pg
  obtain ⟨F,hF⟩ := trace_of_periodic (f := fun t => Complex.I * f t) (continuous_const.mul hf : Continuous (fun t => Complex.I * f t))
    (fun t => congrArg (Complex.I * ·) (pf t))
  have hread : ⟪read G,read F⟫ = 0 := by
    rw [L2.inner_def]
    calc
      _ = ∫ t : LogTheta, ⟪G t,F t⟫ ∂haarAddCircle := by
        apply integral_congr_ae
        filter_upwards [read_eq G,read_eq F] with t ht ht'
        rw [ht,ht']
      _ = 0 := by
        rw [integral_haarAddCircle,← AddCircle.intervalIntegral_preimage _ 0,zero_add]
        simp only [hF,hG,hz,smul_zero]
  have hzero : ⟪fourierBasis.repr (read G),fourierBasis.repr (read F)⟫ = 0 := by
    have h := norm_sub_sq_real (fourierBasis.repr (read G)) (fourierBasis.repr (read F))
    rw [← map_sub] at h
    simp only [LinearIsometryEquiv.norm_map] at h
    linarith only [h,norm_sub_sq_real (read G) (read F),hread]
  have hs := lp.hasSum_inner (𝕜 := ℝ) (fourierBasis.repr (read G)) (fourierBasis.repr (read F))
  rw [hzero] at hs
  apply hs.congr_fun
  intro n
  rw [read_coeff hG,read_coeff hF,mean_mul]

variable {a x : ℝ} {U V : Function2}
def outer (a : ℝ) := Ioi a ×ˢ (univ : Set ℝ)
theorem deriv_mean (n : ℤ) (hx : a < x)
    (hU : ContinuousOn (Function.uncurry U) (outer a))
    (hV : ContinuousOn (Function.uncurry V) (outer a))
    (hd : ∀ y > a, ∀ t, HasDerivAt (fun r => U r t) (V y t) y) :
    HasDerivAt (mode U n) (mode V n x) x := by
  obtain ⟨c, hc, hcx⟩ := exists_between hx
  have hsub : Icc c (x+1) ⊆ Ioi a := fun _ hy => hc.trans_le hy.1
  have hn := Icc_mem_nhds hcx (show x < x+1 by linarith)
  obtain ⟨B,hB⟩ := rectangle_bound isCompact_Icc
    (hV.mono (Set.prod_mono hsub (Set.Subset.refl univ)))
  have hcU {y : ℝ} (hy : y ∈ Ioi a) : Continuous (fun t => Circle.weight n t * U y t) :=
    (continuous_weight n).mul (continuous_slice hU hy)
  have hcV : Continuous (fun t => Circle.weight n t * V x t) :=
    (continuous_weight n).mul (continuous_slice hV hx)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y t => Circle.weight n t * U y t) (F' := fun y t => Circle.weight n t * V y t)
    (bound := fun _ => B) (a := 0) (b := 2*π) (μ := volume) hn ?_
    ((hcU hx).intervalIntegrable _ _) hcV.aestronglyMeasurable ?_
    (continuous_const.intervalIntegrable _ _) ?_).2.div_const ((2*π : ℝ) : ℂ)
  · filter_upwards [hn] with y hy
    exact (hcU (hsub hy)).aestronglyMeasurable
  · exact .of_forall fun t ht y hy => by
      rw [norm_mul, norm_weight, one_mul]
      exact hB y hy t (period_inclusion ht)
  · exact .of_forall fun t _ y hy => (hd y (hsub hy) t).const_mul (Circle.weight n t)

/-- The radial Helmholtz equation in the exterior of a disk, written
before taking Fourier coefficients. The direction parameter is periodic. -/
structure Exterior (a : ℝ) (U V W D B : Function2) : Prop where
  radius : 0 ≤ a
  value : ContinuousOn (Function.uncurry U) (outer a)
  first : ContinuousOn (Function.uncurry V) (outer a)
  second : ContinuousOn (Function.uncurry W) (outer a)
  angle : ∀ x > a, Continuous (D x)
  angular : ∀ x > a, Continuous (B x)
  period : ∀ x > a, Function.Periodic (U x) (2*π)
  dr : ∀ x > a, ∀ t, HasDerivAt (fun y => U y t) (V x t) x
  drr : ∀ x > a, ∀ t, HasDerivAt (fun y => V y t) (W x t) x
  dt : ∀ x > a, ∀ t, HasDerivAt (U x) (D x t) t
  dtt : ∀ x > a, ∀ t, HasDerivAt (D x) (B x t) t
  eq : ∀ x > a, ∀ t, W x t = -(x:ℂ)⁻¹ * V x t + (-((x:ℂ)^2)⁻¹ * B x t + (-1:ℂ) * U x t)
  radiation : ∀ ε : ℝ, 0 < ε → ∀ᶠ x in atTop, ∀ t, Real.sqrt x * ‖V x t - Complex.I * U x t‖ < ε

variable {W D B : Function2}
theorem Exterior.deriv_period (h : Exterior a U V W D B) (hx : a < x) :
    Function.Periodic (V x) (2*π) := by
  intro t
  apply (h.dr x hx (t + 2*π)).unique
  apply (h.dr x hx t).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact h.period y hy t

theorem Exterior.angular_mean (h : Exterior a U V W D B) (hx : a < x) (j : ℤ) :
    mean j (B x) = -((j:ℂ)^2 * mean j (U x)) := by
  have hp := h.period x hx
  have he : D x (2*π) = D x 0 := by
    have hd : HasDerivAt (fun t => U x (t + 2*π)) (D x (2*π)) (0:ℝ) := by
      simpa only [Function.comp_def,zero_add,one_smul] using
        (h.dt x hx (0 + 2*π)).scomp (0:ℝ) ((hasDerivAt_id' (0:ℝ)).add_const (2*π))
    rw [show (fun t => U x (t+2*π)) = U x from funext hp] at hd
    exact hd.unique (h.dt x hx 0)
  rw [mean_deriv j (h.dtt x hx) (h.angular x hx) he,
    mean_deriv j (h.dt x hx) (h.angle x hx) hp.eq]
  linear_combination ((j:ℂ)^2 * mean j (U x)) * Complex.I_sq

theorem Exterior.ode (h : Exterior a U V W D B) (hx : a < x) (j : ℤ) :
    HasDerivAt (mode V j) (((j:ℝ)^2/x^2 - 1) • mode U j x - x⁻¹ • mode V j x) x := by
  refine (deriv_mean j hx h.first h.second h.drr).congr_deriv ?_
  have hV := continuous_slice h.first (show x ∈ Ioi a from hx)
  have hU := continuous_slice h.value (show x ∈ Ioi a from hx)
  have he : W x = fun t => -(x:ℂ)⁻¹ * V x t + (-((x:ℂ)^2)⁻¹ * B x t + (-1:ℂ) * U x t) :=
    funext (h.eq x hx)
  unfold mode
  rw [he,mean_add j (f := fun t => -(x:ℂ)⁻¹ * V x t)
    (g := fun t => -((x:ℂ)^2)⁻¹ * B x t + (-1:ℂ) * U x t) (continuous_const.mul hV)
    ((continuous_const.mul (h.angular x hx)).add (continuous_const.mul hU)),
    mean_add j (f := fun t => -((x:ℂ)^2)⁻¹ * B x t) (g := fun t => (-1:ℂ) * U x t)
      (continuous_const.mul (h.angular x hx)) (continuous_const.mul hU)]
  simp only [mean_mul,h.angular_mean hx,Complex.real_smul]
  push_cast
  ring

theorem Exterior.modes (h : Exterior a U V W D B) (j : ℤ) :
    Mode a j (mode U j) (mode V j) := by
  refine ⟨fun _ hx => deriv_mean j hx h.value h.first h.dr,fun _ hx => h.ode hx j,?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h.radiation (ε/2) (half_pos hε),eventually_gt_atTop a] with r hb hr
  have hr' := h.radius.trans_lt hr
  let E := fun t => V r t + (-Complex.I) * U r t
  have he : mode V j r - Complex.I * mode U j r = mean j E := by
    unfold mode E
    rw [mean_add j (f := V r) (g := fun t => -Complex.I * U r t)
      (continuous_slice h.first hr) (continuous_const.mul (continuous_slice h.value hr)),
      mean_mul,neg_mul,sub_eq_add_neg]
  have hs := Real.sqrt_pos.mpr hr'
  have hm : ‖mean j E‖ ≤ (ε/2) / Real.sqrt r := by
    have hl (t : ℝ) (_ : t ∈ uIoc 0 (2*π)) :
        ‖Circle.weight j t * E t‖ ≤ (ε/2) / Real.sqrt r := by
      rw [norm_mul,Circle.norm_weight,one_mul,le_div_iff₀ hs,mul_comm]
      simpa only [E,neg_mul,sub_eq_add_neg] using (hb t).le
    rw [mean,norm_div,Complex.norm_real,Real.norm_eq_abs,div_le_iff₀ (by positivity)]
    simpa only [sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const hl
  rw [dist_zero_right,he,norm_smul,Real.norm_eq_abs,abs_of_pos hs,mul_comm]
  exact ((le_div_iff₀ hs).mp hm).trans_lt (half_lt_self hε)

/-- Polar form of exterior uniqueness at unit frequency. The single
flux integral is unnormalized, since its value is zero. -/
theorem exterior_zero (h : Exterior a U V W D B) (hx : a < x)
    (hz : (∫ t in (0:ℝ)..2*π, ⟪V x t,Complex.I * U x t⟫) = 0) :
    ∀ y > a, ∀ t, U y t = 0 := by
  have hs := (parseval _ _ (continuous_slice h.value hx) (continuous_slice h.first hx)
    (h.period x hx) (h.deriv_period hx) hz).mul_left x
  rw [mul_zero] at hs
  have hall := flux_zero h.radius h.modes hx hs
  intro y hy t
  have e (j : ℤ) : (0:ℂ) = mean j (U y) := (hall j y hy).1.symm
  have hsum := reconstruct (continuous_slice h.value hy) (h.period y hy)
    (c := fun _ => 0) e (by simp) t
  simpa using hsum.tsum_eq.symm

end Rotating.RellichMode
#print axioms Rotating.RellichMode.exterior_zero
#print axioms Rotating.RellichMode.parseval
