import FiberKernel

noncomputable section
namespace Rotating
open Set MeasureTheory Real
variable {n : ℕ} {a : ℝ}

theorem section_distance (x a : ℝ) (y : Point (n+2)) :
    ‖sectionPoint 0 x a - y‖ = √((x-y 0)^2+(a-(transverse y) 0)^2+
      ‖transverse (transverse y)‖^2) := by
  let p : Point (n+2) := sectionPoint 0 x a
  have h0 : (p-y) 0 = x-y 0 := by simp [p,sectionPoint]
  have h1 : transverse (p-y) 0 = a-transverse y 0 := by simp [transverse,p,sectionPoint]
  have h2 : transverse (transverse (p-y)) = -transverse (transverse y) := by
    ext i
    simp [transverse,p,sectionPoint]
    intro h
    have e := congrArg Fin.val h
    simp at e
  change ‖p-y‖ = _
  rw [← sqrt_sq (norm_nonneg (p-y)),transverse_sq,transverse_sq (transverse (p-y)),h0,h1,h2,
    norm_neg,add_assoc ((x-y 0)^2)]

theorem volume_return (hn : 1 ≤ n) (v : ℝ → ℝ → ℂ) (x : ℝ) (ha : 0 < a)
    (hc : Continuous (revolve (n := n+1) v)) (hs : HasCompactSupport (revolve (n := n+1) v))
    (hw : ∀ᵐ s ∂(volume : Measure ℝ), IntegrableOn
      (fun p : ℝ × ℝ => (p.2:ℂ)^(n-1) * sliceG n (v s) (x-s) a p.1 p.2) upperPlane)
    (hp : ∀ᵐ s ∂(volume : Measure ℝ), IntegrableOn (polarWeight n (sliceG n (v s) (x-s) a))
      positiveAngles) :
    (↑(√a):ℂ)^n * readMeridian 0 (freeField (revolve (n := n+1) v)) x a =
    ∫ s, ∫ b in Ioi (0:ℝ), (↑(√b):ℂ)^n * v s b *
      meridianIntegral angularArea (sampled green) (n+2) (fun _ => 1)
        (wallD (x-s) a b) (2*√(a*b)) := by
  let z : Point (n+2) := sectionPoint 0 x a
  let G := fun s (q : Point (n+1)) => sliceG n (v s) (x-s) a (q 0) ‖transverse q‖
  have eq : (fun y => revolve v y * green (n+2) ‖z-y‖) =
      (fun y => G (y 0) (transverse y)) := by
    funext y
    have h : √((transverse y 0)^2+‖transverse (transverse y)‖^2) = ‖transverse y‖ := by
      rw [← transverse_sq,sqrt_sq (norm_nonneg _)]
    simp only [G,sliceG,revolve,z,section_distance,h]
  have hi : Integrable (fun y : Point (n+2) => G (y 0) (transverse y)) := by
    rw [← eq]
    have hf := (hs.convolutionExists_right (ContinuousLinearMap.mul ℝ ℂ)
      (green_local (n := n+2) (by omega)) hc z).integrable_swap
    simpa [fundamental,onRadius,mul_comm] using hf
  have hj : Integrable (Function.uncurry G)
      ((volume : Measure ℝ).prod (volume : Measure (Point (n+1)))) := by
    apply ((splitPoint_volume (n+1)).integrable_comp_emb (splitPoint (n+1)).measurableEmbedding).mp
    simpa only [Function.comp_def,splitPoint_apply,Function.uncurry] using hi
  change _ * freeField (revolve v) z = _
  rw [field_eq,eq,split_integral G hi,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hw,hp,hj.prod_right_ae] with s h1 h2 h3
  exact fiber_kernel hn (v s) (x-s) ha h3 h1 h2

end Rotating
#print axioms Rotating.volume_return
