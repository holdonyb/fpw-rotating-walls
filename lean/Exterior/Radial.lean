import Exterior.Distance
import Rotating.Spherical

noncomputable section
namespace Rotating
open Filter Real Topology
variable {n : ℕ}

def cisR (r : ℝ) := Complex.exp (Complex.I * r)

@[simp] theorem cisNorm (r : ℝ) : ‖cisR r‖ = 1 := by
  rw [cisR,mul_comm,Complex.norm_exp_ofReal_mul_I]

theorem cisAdd (r s : ℝ) : cisR (r+s) = cisR r * cisR s := by
  simp only [cisR,Complex.ofReal_add,mul_add,Complex.exp_add]

theorem cisDist (r s : ℝ) : ‖cisR r - cisR s‖ ≤ |r-s| := by
  have h : cisR r - cisR s = (cisR (r-s)-1) * cisR s := by
    rw [sub_mul,one_mul,← cisAdd,sub_add_cancel]
  rw [h,norm_mul,cisNorm,mul_one,← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- Scalar estimates at a positive radius. This involves no source,
direction, restriction map, or exterior field. -/
structure ScalarTail (n : ℕ) (G D : ℝ → ℂ) (A : ℂ) (B T : ℝ) : Prop where
  large : 1 ≤ T
  const : 0 ≤ B
  measurable : Measurable G
  measurableD : Measurable D
  deriv : ∀ d ≥ T, HasDerivAt G (D d) d
  field : ∀ d ≥ T, weight n d * ‖G d‖ ≤ B
  slope : ∀ d ≥ T, weight n d * ‖D d - Complex.I * G d‖ ≤ B / d
  expansion : ∀ d ≥ T, ‖(weight n d : ℂ) * cisR (-d) * G d - A‖ ≤ B / d

def sphereD (A : ℂ) (r : ℝ) :=
  Complex.I * spherical A r - spherical A r / r

theorem weight_three (r : ℝ) : weight 3 r = r := by
  norm_num [weight]

theorem sphere_tail (A : ℂ) : ScalarTail 3 (spherical A) (sphereD A) A ‖A‖ 1 := by
  have hn (r : ℝ) (hr : 1 ≤ r) : ‖spherical A r‖ = ‖A‖ / r := by
    have hp : 0 < r := by linarith
    change ‖A * cisR r / (r : ℂ)‖ = _
    rw [norm_div,norm_mul,cisNorm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  refine ⟨le_rfl,norm_nonneg _,?_,?_,?_,?_,?_,?_⟩
  · unfold spherical
    fun_prop
  · unfold sphereD spherical
    fun_prop
  · intro r hr
    have hp := Complex.ofReal_ne_zero.mpr (show r ≠ 0 by linarith)
    have hid := (hasDerivAt_id' r).ofReal_comp
    have he := ((hid.const_mul Complex.I).cexp.const_mul A).div hid hp
    convert! he using 1
    unfold sphereD spherical
    simp only [Complex.ofReal_one,mul_one]
    field_simp
  · intro r hr
    rw [weight_three,hn r hr,mul_div_cancel₀ _ (by linarith : r ≠ 0)]
  · intro r hr
    have h : 0 < r := by linarith
    unfold sphereD
    rw [weight_three,sub_right_comm,sub_self,zero_sub,norm_neg,norm_div,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos h,hn r hr,mul_div_cancel₀ _ h.ne']
  · intro r hr
    have h : 0 < r := by linarith
    have hne := Complex.ofReal_ne_zero.mpr h.ne'
    have heq : (weight 3 r : ℂ) * cisR (-r) * spherical A r = A := by
      rw [weight_three]
      change (r:ℂ) * cisR (-r) * (A * cisR r / r) = _
      calc
        _ = A * (cisR (-r) * cisR r) := by field_simp
        _ = _ := by rw [← cisAdd,neg_add_cancel]; simp [cisR]
    rw [heq,sub_self,norm_zero]
    positivity

end Rotating
