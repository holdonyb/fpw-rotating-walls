import ZeroCritical
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! Fourier integration lemmas adapted from the planar revision ecb4057,
Oscillation, RegularRadial, RegularPolar and WallModesODE. Here the
endpoint may be any parametrized curve with two tangent components. -/
noncomputable section
namespace Rotating.Circle
open MeasureTheory Set Filter Topology FPW FPW.StripPacked EndTrace
open scoped Real

noncomputable def oscExp (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

@[simp] theorem norm_oscExp (x : ℝ) : ‖oscExp x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I x

def weight (n : ℤ) (t : ℝ) : ℂ := oscExp (-(n : ℝ) * t)

def mean (n : ℤ) (f : ℝ → ℂ) : ℂ :=
  (∫ t in (0 : ℝ)..2 * π, weight n t * f t) / ((2 * π : ℝ) : ℂ)

theorem norm_weight (n : ℤ) (t : ℝ) : ‖weight n t‖ = 1 := norm_oscExp _

theorem continuous_weight (n : ℤ) : Continuous (weight n) := by unfold weight oscExp; fun_prop

theorem weight_deriv (n : ℤ) (t : ℝ) :
    HasDerivAt (weight n) (-(Complex.I * (n : ℂ)) * weight n t) t := by
  refine (((((hasDerivAt_id' t).const_mul (-(n : ℝ))).ofReal_comp).mul_const
    Complex.I).cexp).congr_deriv ?_
  unfold weight oscExp
  simp only [mul_one, Complex.ofReal_neg, Complex.ofReal_intCast]
  ring

theorem weight_endpoints (n : ℤ) : weight n (2 * π) = weight n 0 := by
  have h := Complex.exp_int_mul_two_pi_mul_I (-n)
  rw [Int.cast_neg] at h
  simp only [weight, oscExp, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_intCast,
    Complex.ofReal_ofNat, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  rw [mul_assoc, h]

theorem mean_deriv (n : ℤ) {f g : ℝ → ℂ} (h : ∀ t, HasDerivAt f (g t) t)
    (hg : Continuous g) (hf : f (2 * π) = f 0) :
    mean n g = Complex.I * (n : ℂ) * mean n f := by
  have hc : Continuous (fun t => -(Complex.I * (n : ℂ)) * weight n t) :=
    continuous_const.mul (continuous_weight n)
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := 0) (b := 2 * π) (u := weight n) (v := f)
    (u' := fun t => -(Complex.I * (n : ℂ)) * weight n t) (v' := g)
    (fun t _ => weight_deriv n t) (fun t _ => h t) (hc.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _)
  rw [weight_endpoints, hf, sub_self] at hi
  simp_rw [mul_assoc (-(Complex.I * (n : ℂ))) (weight n _) _] at hi
  rw [intervalIntegral.integral_const_mul] at hi
  rw [mean, mean, hi]
  ring

theorem mean_add (n : ℤ) {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    mean n (fun t => f t + g t) = mean n f + mean n g := by
  unfold mean
  have h₁ : Continuous (fun t => weight n t * f t) := (continuous_weight n).mul hf
  have h₂ : Continuous (fun t => weight n t * g t) := (continuous_weight n).mul hg
  simp_rw [mul_add]
  rw [intervalIntegral.integral_add (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _), add_div]

theorem mean_mul (n : ℤ) (c : ℂ) (f : ℝ → ℂ) :
    mean n (fun t => c * f t) = c * mean n f := by
  unfold mean
  simp_rw [mul_left_comm (weight n _) c _]
  rw [intervalIntegral.integral_const_mul, mul_div_assoc]

theorem period_inclusion : uIoc 0 (2*π) ⊆ Icc 0 (2*π) := by
  rw [uIoc_of_le (by positivity : (0 : ℝ) ≤ 2*π)]
  exact Ioc_subset_Icc_self

private theorem phase_shift (n j : ℤ) (t : ℝ) :
    weight n t * wallPhase t ^ j = weight (n-j) t := by
  unfold weight wallPhase oscExp
  rw [← Complex.exp_int_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Multiply under the integral by an absolutely convergent Fourier
series. The unexpanded factor need only be continuous. -/
theorem convolution_mean {c : ℤ → ℂ} {V : ℝ → ℂ} (n : ℤ)
    (hc : Summable (fun j => ‖c j‖))
    (hv : ∀ t, HasSum (fun j => c j * wallPhase t ^ j) (V t))
    {f : ℝ → ℂ} (hf : Continuous f) :
    mean n (fun t => V t * f t) = ∑' j, c j * mean (n-j) f := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 2*π)).exists_bound_of_continuousOn
    hf.continuousOn
  let A := fun (j : ℤ) (t : ℝ) => c j * (weight (n-j) t * f t)
  have hs (t : ℝ) : HasSum (fun j => A j t) (weight n t * (V t * f t)) := by
    have h := ((hv t).mul_right (f t)).mul_left (weight n t)
    have he (j : ℤ) : A j t = weight n t * (c j * wallPhase t ^ j * f t) := by
      unfold A
      rw [← phase_shift]
      ring
    simpa only [he] using h
  have hi : HasSum (fun j => ∫ t in (0 : ℝ)..2*π, A j t)
      (∫ t in (0 : ℝ)..2*π, weight n t * (V t * f t)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (F := A) (fun j _ => ‖c j‖ * B) ?_ ?_ ?_ ?_ ?_
    · exact fun j => (continuous_const.mul ((continuous_weight (n-j)).mul hf)).aestronglyMeasurable
    · intro j
      exact .of_forall fun t ht => by
        simp only [A, norm_mul, norm_weight, one_mul]
        exact mul_le_mul_of_nonneg_left (hB t (period_inclusion ht)) (norm_nonneg _)
    · exact .of_forall (fun _ _ => hc.mul_right B)
    · exact intervalIntegrable_const
    · exact .of_forall (fun t _ => hs t)
  have h := (hi.div_const ((2*π : ℝ) : ℂ)).tsum_eq.symm
  simpa only [mean, A, intervalIntegral.integral_const_mul, mul_div_assoc] using h

/-- A classical tangential derivative suffices to identify the result
of the endpoint recursion with the actual top trace at full order. -/
theorem recover_trace {s : ℕ} {g : Frame} {z : Samples}
    (Z : Index → ℝ → ℂ) (v : Fin 2 → ℝ → ℂ)
    (hc : ∀ ν : Index, ν.length ≤ s → Continuous (Z ν))
    (hv : ∀ i, Continuous (v i))
    (hper : ∀ ν : Index, ν.length < s → Z ν (2*π) = Z ν 0)
    (hder : ∀ ν : Index, ν.length < s → ∀ t, HasDerivAt (Z ν)
      (v 0 t * Z (0::ν) t + v 1 t * Z (1::ν) t) t)
    (hexp : ∀ q, q < s → ∀ i t,
      HasSum (fun k => tangent q (g q i) k * wallPhase t ^ k) (v i t))
    (hbase : ∀ ν : Index, ν.length ≤ s → endpoint 0 (z ν) = fun n => mean n (Z ν)) :
    endpoint s (tower g z s []) = fun n => mean n (Z []) := by
  apply tower_coeff (Z := fun ν n => mean n (Z ν)) hbase _ _ _ (by simp)
  intro q ν hq n
  have h0 := hc (0::ν) (by simp;omega)
  have h1 := hc (1::ν) (by simp;omega)
  have h i := convolution_mean (f := Z (i::ν)) n (tangent_bound q (g q i)).1 (hexp q (by omega) i)
  rw [← h 0 h0,← h 1 h1,← mean_add (f := fun t => v 0 t * Z (0::ν) t) (g := fun t => v 1 t * Z (1::ν) t) _ ((hv 0).mul h0) ((hv 1).mul h1)]
  exact mean_deriv n (hder ν (by omega))
    (((hv 0).mul h0).add ((hv 1).mul h1)) (hper ν (by omega))


theorem curve_derivative {p : ℝ → Point 2} {d : Point 2} {t : ℝ}
    {f : Wave 2} (hp : HasDerivAt p d t) (hf : DifferentiableAt ℝ f (p t)) :
    HasDerivAt (fun r => f (p r))
      ((d 0 : ℂ) * partialD 0 f (p t) + (d 1 : ℂ) * partialD 1 f (p t)) t := by
  apply (hf.hasFDerivAt.comp_hasDerivAt t hp).congr_deriv
  have e : d = d 0 • EuclideanSpace.single 0 1 + d 1 • EuclideanSpace.single 1 1 := by
    ext i
    fin_cases i <;> simp
  conv_lhs => rw [e]
  rw [map_add,map_smul,map_smul,Complex.real_smul,Complex.real_smul]
  rfl

end Rotating.Circle
#print axioms Rotating.Circle.recover_trace
