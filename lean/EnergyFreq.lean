import PhysicalWall
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Real.Pi.Bounds
open SchwartzMap FourierTransform
open scoped Real RealInnerProductSpace

noncomputable section
namespace Rotating.Energy
open MeasureTheory Metric Filter Topology Set LineDeriv

abbrev Plane := Point 2
abbrev Smooth := 𝓢(Plane,ℂ)
abbrev Square := Lp ℂ 2 (volume : Measure Plane)

def diff (i : Fin 2) (f : Smooth) : Smooth :=
  lineDerivOp (EuclideanSpace.single i (1:ℝ)) f

theorem square_integral (f : Smooth) :
    (∫ x, ‖f x‖^2) = ‖f.toLp 2‖^2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [f.coeFn_toLp 2 volume] with x hx
  rw [hx,real_inner_self_eq_norm_sq]

theorem square_int (f : Smooth) : Integrable (fun x => ‖f x‖^2) := by
  have h : MemLp f (↑(2:ℕ)) volume := f.memLp _ _
  exact h.integrable_norm_pow (by norm_num)

theorem frequency (i : Fin 2) (f : Smooth) (x : Plane) :
    ‖𝓕 (diff i f) x‖^2 = (2*π)^2 * (x i)^2 * ‖𝓕 f x‖^2 := by
  have h : (inner ℝ · (EuclideanSpace.single i (1:ℝ) : Plane)).HasTemperateGrowth :=
    ((innerSL ℝ).flip _).hasTemperateGrowth
  rw [diff, fourier_lineDerivOp_eq]
  simp only [smul_apply,smulLeftCLM_apply h]
  simp only [
    EuclideanSpace.inner_single_right,conj_trivial,one_mul,norm_smul,norm_mul,
    Complex.norm_I,mul_one,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos Real.pi_pos,mul_pow,sq_abs]
  ring

theorem cutoff_estimate (f : Smooth) {R a : ℝ} (hR : 0 < R)
    (ha : ∀ x ∈ closedBall (0 : Plane) R, ‖𝓕 f x‖ ≤ a) :
    R^2 * ‖f.toLp 2‖^2 ≤
      volume.real (closedBall (0 : Plane) R) * (R^2 * a^2) +
      (‖(diff 0 f).toLp 2‖^2 + ‖(diff 1 f).toLp 2‖^2) := by
  let S := closedBall (0 : Plane) R
  have hS : MeasurableSet S := measurableSet_closedBall
  have hi : Integrable (S.indicator (fun _ => R^2*a^2)) volume :=
    (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator hS
  have hh := integral_mono ((square_int (𝓕 f)).const_mul (R^2))
    (hi.add ((square_int (𝓕 (diff 0 f))).add (square_int (𝓕 (diff 1 f))))) (by
      intro x
      simp only [Pi.add_apply,frequency]
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx]
        apply le_add_of_le_of_nonneg _ (by positivity)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (ha x hx) _) (sq_nonneg _)
      rw [indicator_of_notMem hx,zero_add]
      have hx' : R < ‖x‖ := by simpa [S,mem_closedBall] using hx
      have h1 : R^2 ≤ ‖x‖^2 := by gcongr
      have h2 : (1:ℝ) ≤ (2*π)^2 := by nlinarith [Real.pi_gt_three]
      have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖x‖)
      rw [one_mul] at h3
      have h4 := mul_le_mul_of_nonneg_right (h1.trans h3) (sq_nonneg ‖𝓕 f x‖)
      rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two] at h4
      linarith)
  rw [integral_const_mul,integral_add' hi ((square_int _).add (square_int _)),
    integral_add' (square_int _) (square_int _),integral_indicator hS,setIntegral_const,
    smul_eq_mul] at hh
  simpa only [square_integral,norm_fourier_toL2_eq] using hh

end Rotating.Energy
#print axioms Rotating.Energy.cutoff_estimate
