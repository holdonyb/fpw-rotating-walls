import AngleExact

noncomputable section
namespace Rotating
open MeasureTheory Real Set
variable {n : ℕ} {a b : ℝ}

def sliceG (n : ℕ) (v : ℝ → ℂ) (x a t u : ℝ) :=
  v (√(t^2+u^2)) * green (n+2) (√(x^2+(a-t)^2+u^2))

def wallD (x a b : ℝ) := √(x^2+(a-b)^2)

theorem sliceG_polar (hn : 1 ≤ n) (v : ℝ → ℂ) (x : ℝ) (ha : 0 < a) (hb : 0 < b)
    (θ : ℝ) :
    polarWeight n (sliceG n v x a) (b,θ) =
      (b:ℂ)^n * v b * angularSample n (wallD x a b) (√(a*b)) θ := by
  have h0 : √((b*cos θ)^2+(b*sin θ)^2) = b := by
    rw [mul_pow,mul_pow,← mul_add,cos_sq_add_sin_sq,mul_one,sqrt_sq hb.le]
  have h1 : x^2 + (a-b*cos θ)^2 + (b*sin θ)^2 =
      wallD x a b ^ 2 + 2*(√(a*b))^2*(1-cos θ) := by
    rw [wallD,sq_sqrt (by positivity),sq_sqrt (by positivity)]
    linear_combination b^2 * sin_sq_add_cos_sq θ
  simp only [polarWeight,sliceG,h0,h1,angularSample,Complex.ofReal_mul]
  rw [mul_pow (b:ℂ)]
  rw [show (b:ℂ)^n = b * (b:ℂ)^(n-1) by rw [← pow_succ',Nat.sub_add_cancel hn]]
  ring

theorem polar_normalization (hn : 1 ≤ n) (v : ℝ → ℂ) (x : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (↑(√a):ℂ)^n * angularArea (n+2) *
      (∫ θ in Ioo (0:ℝ) π, polarWeight n (sliceG n v x a) (b,θ)) =
    (↑(√b):ℂ)^n * v b * meridianIntegral angularArea (sampled green) (n+2)
      (fun _ => 1) (wallD x a b) (2*√(a*b)) := by
  simp_rw [sliceG_polar hn v x ha hb]
  rw [integral_const_mul,← angle_exact hn]
  have h : (↑(√a):ℂ)^n * (b:ℂ)^n = (↑(√b):ℂ)^n * (↑(√(a*b)):ℂ)^n := by
    rw [← mul_pow,← mul_pow,sqrt_mul ha.le,Complex.ofReal_mul,
      mul_left_comm (↑(√b):ℂ),← sq,← Complex.ofReal_pow,sq_sqrt hb.le]
  linear_combination (angularArea (n+2):ℂ) * v b *
    (∫ θ in Ioo (0:ℝ) π, angularSample n (wallD x a b) (√(a*b)) θ) * h

theorem fiber_kernel (hn : 1 ≤ n) (v : ℝ → ℂ) (x : ℝ) (ha : 0 < a)
    (hi : Integrable (fun y : Point (n+1) => sliceG n v x a (y 0) ‖transverse y‖))
    (hw : IntegrableOn (fun p : ℝ × ℝ => (p.2:ℂ)^(n-1) * sliceG n v x a p.1 p.2) upperPlane)
    (hp : IntegrableOn (polarWeight n (sliceG n v x a)) positiveAngles) :
    (↑(√a):ℂ)^n * (∫ y : Point (n+1), sliceG n v x a (y 0) ‖transverse y‖) =
      ∫ b in Ioi (0:ℝ), (↑(√b):ℂ)^n * v b *
        meridianIntegral angularArea (sampled green) (n+2) (fun _ => 1)
          (wallD x a b) (2*√(a*b)) := by
  rw [polar_slice hn _ hi hw,← mul_assoc]
  have h := setIntegral_prod (polarWeight n (sliceG n v x a)) (s := Ioi 0) (t := Ioo 0 π) hp
  unfold positiveAngles
  rw [Measure.volume_eq_prod,h,← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ hb => polar_normalization hn v x ha hb

end Rotating
#print axioms Rotating.fiber_kernel
