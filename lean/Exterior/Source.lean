import Exterior.Translate
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.Calculus.ParametricIntegral

noncomputable section
namespace Rotating
open MeasureTheory Filter Topology
variable {n : ℕ} {μ : Measure (Point n)} {f : Wave n}
variable {G D : ℝ → ℂ} {A : ℂ} {B T M : ℝ} {e : Point n}

def convolutionField (μ : Measure (Point n)) (f : Wave n) (G : ℝ → ℂ) : Wave n :=
  fun x => ∫ y, f y * G ‖x-y‖ ∂μ

def sourceFar (μ : Measure (Point n)) (f : Wave n) (A : ℂ) : Wave n :=
  fun e => ∫ y, f y * planeAmp A e y ∂μ

theorem ScalarTail.bounded (s : ScalarTail n G D A B T) (hn : 1 ≤ n)
    {d : ℝ} (hd : T ≤ d) : ‖G d‖ ≤ B ∧ ‖D d‖ ≤ 2*B := by
  have h1 := s.large.trans hd
  have h2 : 1 ≤ weight n d := Real.one_le_rpow h1
    (by have : (1:ℝ) ≤ n := by exact_mod_cast hn
        linarith)
  have h3 := (le_mul_of_one_le_left (norm_nonneg _) h2).trans (s.field d hd)
  have h4 := ((le_mul_of_one_le_left (norm_nonneg _) h2).trans (s.slope d hd)).trans
    (div_le_self s.const h1)
  have h5 := norm_le_norm_sub_add (D d) (Complex.I * G d)
  rw [norm_mul,Complex.norm_I,one_mul] at h5
  exact ⟨h3,by linarith⟩

theorem ScalarTail.differentiate (s : ScalarTail n G D A B T) (hn : 1 ≤ n)
    (hf : Integrable f μ) (hm : 0 ≤ M) (hy : ∀ᵐ y ∂μ, ‖y‖ ≤ M)
    (he : ‖e‖ = 1) {r : ℝ} (hr : 2*M+2*T+1 < r) :
    Integrable (fun y => f y * G (rangeTo e y r)) μ ∧
    Integrable (fun y => f y * raySlope D e y r) μ ∧
    HasDerivAt (fun t => convolutionField μ f G (t • e))
      (∫ y, f y * raySlope D e y r ∂μ) r := by
  let L := 2*M+2*T+1
  let W := fun t y => f y * G (rangeTo e y t)
  let V := fun t y => f y * raySlope D e y t
  have ht (t : ℝ) (h : L < t) : 2*M+1 ≤ t := by unfold L at h; linarith [s.large]
  have hh (y : Point n) (h : ‖y‖ ≤ M) (t : ℝ) (ht' : L < t) :
      T ≤ rangeTo e y t := by
    have := (range_bounds he h (ht t ht')).lower
    unfold L at ht'
    linarith
  have hg (t : ℝ) : Measurable (fun y => G (rangeTo e y t)) :=
    s.measurable.comp (show Measurable (fun y => rangeTo e y t) by unfold rangeTo; fun_prop)
  have hv : Measurable (fun y => raySlope D e y r) := by
    have hmD := s.measurableD
    unfold raySlope speed rangeTo
    have hc : Measurable (fun y => r - inner ℝ e y) :=
      (show Continuous (fun y => r - inner ℝ e y) by fun_prop).measurable
    have hd : Measurable (fun y => ‖r • e - y‖) := by fun_prop
    exact (Complex.measurable_ofReal.comp (hc.div hd)).mul (hmD.comp hd)
  have hi : Integrable (W r) μ :=
    hf.mul_bdd (hg r).aestronglyMeasurable
      (hy.mono fun y h => (s.bounded hn (hh y h r hr)).1)
  have hbound : ∀ᵐ y ∂μ, ∀ t ∈ Set.Ioi L, ‖V t y‖ ≤ ‖f y‖ * (2*B) := by
    filter_upwards [hy] with y h
    intro t ht'
    have hs := (range_bounds he h (ht t ht')).speed_unit
    dsimp only [V,raySlope]
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact (mul_le_of_le_one_left (norm_nonneg _) hs).trans (s.bounded hn (hh y h t ht')).2
  have hd : ∀ᵐ y ∂μ, ∀ t ∈ Set.Ioi L, HasDerivAt (fun u => W u y) (V t y) t := by
    filter_upwards [hy] with y h
    intro t ht'
    exact (s.ray_deriv he (hh y h t ht')).const_mul (f y)
  exact ⟨hi,hasDerivAt_integral_of_dominated_loc_of_deriv_le (Ioi_mem_nhds hr)
    (Eventually.of_forall fun t => hf.aestronglyMeasurable.mul (hg t).aestronglyMeasurable)
    hi (hf.aestronglyMeasurable.mul hv.aestronglyMeasurable) hbound (hf.norm.mul_const _) hd⟩

end Rotating
