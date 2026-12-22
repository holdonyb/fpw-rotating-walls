import HalfPolar
noncomputable section
namespace Rotating
open MeasureTheory Set Real
variable {n : ℕ}

def angularSample (n : ℕ) (D s θ : ℝ) :=
  ((sin θ:ℝ):ℂ)^(n-1) * green (n+2) (√(D^2+2*s^2*(1-cos θ)))

theorem half_angle_mass (hn : 1 ≤ n) (s θ : ℝ) :
    2 * s^n * (sin (2*θ))^(n-1) = (2*s) * chord (2*s) θ ^ (n-1) := by
  rw [sin_two_mul,chord,show 2*s*sin θ*cos θ = s*(2*sin θ*cos θ) by ring,
    mul_pow s,← mul_assoc, mul_assoc (2:ℝ) s,← pow_succ',Nat.sub_add_cancel hn]

theorem angle_exact (hn : 1 ≤ n) (D s : ℝ) :
    (angularArea (n+2) : ℂ) * (s:ℂ)^n *
      (∫ θ in Ioo (0:ℝ) π, angularSample n D s θ) =
      meridianIntegral angularArea (sampled green) (n+2) (fun _ => 1) D (2*s) := by
  have he := intervalIntegral.smul_integral_comp_mul_left (angularSample n D s)
    (a := 0) (b := π/2) (2:ℝ)
  rw [mul_zero,show 2*(π/2) = π by ring] at he
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le pi_pos.le,← he,
    Complex.real_smul,meridianIntegral,angular,show n+2-3=n-1 by omega,
    mul_assoc (angularArea (n+2):ℂ),← mul_assoc ((s:ℂ)^n),
    mul_assoc (angularArea (n+2):ℂ)]
  apply congrArg (fun v : ℂ => (angularArea (n+2):ℂ) * v)
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro θ _
  have h : √(D^2+2*s^2*(1-cos (2*θ))) = separation D (2*s) θ := by
    rw [separation,angleU,Real.cos_two_mul]
    rw [show cos θ ^ 2 = 1 - sin θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ]]
    congr 1
    ring
  have hm := congrArg Complex.ofReal (half_angle_mass hn s θ)
  simp only [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat] at hm
  simp only [angularSample,h,sampled,angWeight,mul_one,Complex.ofReal_pow,Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  linear_combination green (n+2) (separation D (2*s) θ) * hm

end Rotating
#print axioms Rotating.angle_exact
