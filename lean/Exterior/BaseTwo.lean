import Exterior.Ladder
import FPW.Hankel

noncomputable section
namespace Rotating
open Real Filter Topology FPW

def cyl (c : ℂ) (r : ℝ) := c * hankel0 |r|
def cylD (c : ℂ) (r : ℝ) := c * hankel0D |r|

theorem cyl_first (c : ℂ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (cyl c) (cylD c r) r := by
  rw [cylD,abs_of_pos hr]
  apply ((hasDerivAt_hankel0 hr).const_mul c).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hr] with t ht
  simp only [cyl,abs_of_pos ht]

theorem cyl_second (c : ℂ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (cylD c) (odeR 2 (cyl c) (cylD c) r) r := by
  have he : odeR 2 (cyl c) (cylD c) r = c * hankel0DD r := by
    have hr' := Complex.ofReal_ne_zero.mpr hr.ne'
    unfold odeR cyl cylD
    rw [abs_of_pos hr]
    push_cast
    field_simp
    linear_combination -c * hankel0_ode hr
  rw [he]
  apply ((hasDerivAt_hankel0D hr).const_mul c).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hr] with t ht
  simp only [cylD,abs_of_pos ht]

theorem weight_two (r : ℝ) : weight 2 r = √r := by
  rw [sqrt_eq_rpow,weight]
  norm_num

theorem Profile.cylinder (c : ℂ) : Profile 2 (cyl c) (cylD c) (c*hankelGamma) := by
  refine ⟨⟨‖c‖ * ‖hankelGamma‖,le_rfl,by positivity,?_,?_,?_,?_,?_,?_⟩,
    fun _ hr => cyl_first c hr,fun _ hr => cyl_second c hr⟩
  · apply measurable_of_continuousOn_compl_singleton (0:ℝ)
    intro r hr
    have h := (hasDerivAt_hankel0 (abs_pos.mpr (show r ≠ 0 from hr))).continuousAt
    exact (continuousAt_const.mul (h.comp (continuous_abs.continuousAt))).continuousWithinAt
  · apply measurable_of_continuousOn_compl_singleton (0:ℝ)
    intro r hr
    have h := (hasDerivAt_hankel0D (abs_pos.mpr (show r ≠ 0 from hr))).continuousAt
    exact (continuousAt_const.mul (h.comp (continuous_abs.continuousAt))).continuousWithinAt
  · intro r hr
    exact cyl_first c (by linarith)
  · intro r hr
    have hp : 0 < r := by linarith
    rw [cyl,abs_of_pos hp,weight_two,norm_mul,mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact (le_div_iff₀' (sqrt_pos_of_pos hp)).mp (hankel0_bound hp)
  · intro r hr
    have hp : 0 < r := by linarith
    rw [cyl,cylD,abs_of_pos hp,weight_two,mul_left_comm Complex.I,← mul_sub,norm_mul,
      mul_left_comm,mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have h := (le_div_iff₀ (by positivity : 0 < 2*r*√r)).mp (hankel0_radiation hp)
    rw [le_div_iff₀ hp]
    linarith [norm_nonneg hankelGamma]
  · intro r hr
    have hp : 0 < r := by linarith
    have hs := Complex.ofReal_ne_zero.mpr (sqrt_pos_of_pos hp).ne'
    have he : (weight 2 r : ℂ) * cisR (-r) * cyl c r - c * hankelGamma =
        c * ((√r : ℂ) * cisR (-r)) * (hankel0 r - hankelGamma *
          Complex.exp (r * Complex.I) / (√r:ℂ)) := by
      rw [cyl,abs_of_pos hp,weight_two,mul_comm (r:ℂ) Complex.I]
      have hc : cisR (-r) * Complex.exp (Complex.I*r) = 1 := by
        change cisR (-r) * cisR r = _
        rw [← cisAdd,neg_add_cancel]; simp [cisR]
      field_simp
      linear_combination c * hankelGamma * hc
    rw [he,norm_mul,norm_mul,norm_mul,cisNorm,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (sqrt_pos_of_pos hp),mul_assoc,mul_div_assoc ‖c‖]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have h := (le_div_iff₀ (by positivity : 0 < 8*r*√r)).mp (hankel0_far hp)
    rw [le_div_iff₀ hp]
    linarith [norm_nonneg hankelGamma]

end Rotating
