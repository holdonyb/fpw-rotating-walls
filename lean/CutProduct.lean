import SpliceTest

noncomputable section
namespace Rotating
open Filter Topology Set MeasureTheory
open scoped RealInnerProductSpace
variable {n : ℕ} {u v : Wave n} {x : Point n}

theorem partial_two (hu : ContDiffAt ℝ 2 u x) (i : Fin n) :
    DifferentiableAt ℝ (partialD i u) x := by
  have h := (hu.fderiv_right (by norm_num : (1 : WithTop ℕ∞)+1 ≤ 2)).differentiableAt (by simp)
  exact h.clm_apply (differentiableAt_const _)

theorem partial_prod (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (i : Fin n) :
    partialD i (u*v) x = partialD i u x * v x + u x * partialD i v x := by
  unfold partialD
  rw [(hu.hasFDerivAt.mul hv.hasFDerivAt).fderiv]
  simp
  ring

theorem second_prod (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) (i : Fin n) :
    partialD i (partialD i (u*v)) x =
    partialD i (partialD i u) x * v x + u x * partialD i (partialD i v) x +
      2 * partialD i u x * partialD i v x := by
  have h : partialD i (u*v) =ᶠ[𝓝 x] partialD i u * v + u * partialD i v := by
    filter_upwards [hu.eventually (by simp),hv.eventually (by simp)] with y hy hz
    exact partial_prod (hy.differentiableAt (by norm_num)) (hz.differentiableAt (by norm_num)) i
  have hu' := hu.differentiableAt (by norm_num)
  have hv' := hv.differentiableAt (by norm_num)
  have h1 := (partial_two hu i).mul hv'
  have h2 := hu'.mul (partial_two hv i)
  change fderiv ℝ (partialD i (u*v)) x _ = _
  rw [h.fderiv_eq,(h1.hasFDerivAt.add h2.hasFDerivAt).fderiv,add_apply]
  change partialD i (partialD i u * v) x + partialD i (u * partialD i v) x = _
  rw [partial_prod (partial_two hu i) hv',partial_prod hu' (partial_two hv i)]
  ring

def cutSource (c w : Wave n) : Wave n := fun y =>
  -(lap c y * w y + ∑ i, 2 * partialD i c y * partialD i w y)

theorem lap_prod_at (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    lap (u*v) x = u x * lap v x - cutSource u v x := by
  change ∑ i, partialD i (partialD i (u*v)) x = _
  simp_rw [second_prod hu hv]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum]
  unfold cutSource lap partialD
  ring

def plane (d : Point n) : Wave n := fun y => Complex.exp (Complex.I * (inner ℝ d y : ℂ))

theorem plane_smooth (d : Point n) : ContDiff ℝ 2 (plane d) := by
  let L := Complex.ofRealCLM.comp (innerSL ℝ d)
  exact (contDiff_const.mul (L.contDiff (n := 2)) : ContDiff ℝ 2 (fun x => Complex.I * L x)).cexp

theorem plane_partial (d : Point n) (i : Fin n) :
    partialD i (plane d) = fun y => plane d y * (Complex.I * (d i:ℂ)) := by
  funext y
  let L := Complex.ofRealCLM.comp (innerSL ℝ d)
  have h : HasFDerivAt (plane d) (plane d y • (Complex.I • L)) y :=
    (L.hasFDerivAt.const_mul Complex.I).cexp
  rw [partialD,h.fderiv]
  simp [L,innerSL_apply_apply,EuclideanSpace.inner_single_right]

theorem plane_lap (d : Point n) (hd : ‖d‖ = 1) (y : Point n) :
    lap (plane d) y + plane d y = 0 := by
  have he (i : Fin n) : partialD i (partialD i (plane d)) y =
      -(plane d y) * (d i:ℂ)^2 := by
    rw [plane_partial]
    have h := ((plane_smooth d).differentiable (by simp) y).hasFDerivAt.mul_const
      (Complex.I * (d i:ℂ))
    rw [partialD,h.fderiv,smul_apply,smul_eq_mul]
    change _ * partialD i (plane d) y = _
    rw [plane_partial]
    linear_combination plane d y * (d i:ℂ)^2 * Complex.I_sq
  have h : ∑ i, (d i:ℂ)^2 = 1 := by
    have hh := EuclideanSpace.norm_sq_eq d
    simp only [hd,one_pow,Real.norm_eq_abs,sq_abs] at hh
    exact_mod_cast hh.symm
  change (∑ i, partialD i (partialD i (plane d)) y) + _ = _
  simp_rw [he]
  rw [← Finset.mul_sum,h,mul_one,neg_add_cancel]

end Rotating
#print axioms Rotating.lap_prod_at
#print axioms Rotating.plane_lap
