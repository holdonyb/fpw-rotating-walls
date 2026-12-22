import PullTransport
noncomputable section
namespace Rotating.Energy.Coordinates
open Set MeasureTheory Filter Topology Metric Pull Meridian Mask Incident
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096
variable {F : Plane ≃ₜ Plane} {μ τ : ℝ} {δ : Smooth}

def liftWave (F : Plane ≃ₜ Plane) (μ τ : ℝ) (δ : Smooth) (x : Plane) :=
  incidentValue μ τ (F x 0) (F x 1) * δ x

theorem lift_off {x : Plane} (hx : x ∉ tsupport ⇑δ) :
    liftWave F μ τ δ =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [zero_away hx] with y hy
  rw [liftWave,hy,mul_zero]

theorem lift_smooth (hF : ContDiff ℝ 1 F)
    (hp : ∀ x ∈ tsupport ⇑δ, 0 < 1+τ*F x 1) :
    ContDiff ℝ 1 (liftWave F μ τ δ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ tsupport ⇑δ
  · have p (j : Fin 2) : ContDiffAt ℝ 1 (fun u => F u j) x :=
      (EuclideanSpace.proj j : Plane →L[ℝ] ℝ).contDiff.contDiffAt.comp x hF.contDiffAt
    have h : ContDiffAt ℝ 1 (fun u => 1+τ*F u 1) x :=
      contDiffAt_const.add (contDiffAt_const.mul (p 1))
    have h1 := Complex.ofRealCLM.contDiff.contDiffAt.comp x
      (h.rpow_const_of_ne (p := μ) (hp x hx).ne')
    have h2 := Complex.ofRealCLM.contDiff.contDiffAt.comp x (p 0)
    exact (h1.mul ((contDiffAt_const (c := Complex.I)).mul h2).cexp).mul
      (δ.smooth 1).contDiffAt
  exact (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq (lift_off hx)

theorem lift_gradient (hF : ContDiff ℝ 1 F)
    (hp : ∀ x ∈ tsupport ⇑δ, 0 < 1+τ*F x 1) (i : Fin 2) (x : Plane) (hx : x ∈ tsupport ⇑δ) :
    partialD i (liftWave F μ τ δ) x =
      incidentSlope μ τ (F x 0) (F x 1) (mat F x 0 i) (mat F x 1 i) (δ x) (partialD i δ x) := by
  let L := fun r : ℝ => x + r • axis i
  have hL : HasDerivAt L (axis i) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (axis i)).const_add x
  have e : L 0 = x := by simp [L]
  have hf := (hF.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq 0 hL e.symm
  have ha (j : Fin 2) : HasDerivAt (fun r => F (L r) j) (mat F x j i) 0 :=
    (EuclideanSpace.proj j : Plane →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hf
  have hv : HasDerivAt (⇑δ ∘ L) (partialD i δ x) 0 :=
    ((δ.smooth 1).differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq 0 hL e.symm
  have hg : HasDerivAt (liftWave F μ τ δ ∘ L) (partialD i (liftWave F μ τ δ) x) 0 :=
    ((lift_smooth hF hp).differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq 0 hL e.symm
  have hb := slope (ha 0) (ha 1) hv μ τ (by rw [e]; exact hp x hx)
  simpa only [Function.comp_apply,e] using hg.unique hb

end Rotating.Energy.Coordinates
#print axioms Rotating.Energy.Coordinates.lift_gradient
