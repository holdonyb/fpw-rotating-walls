import RingFlux
noncomputable section
namespace Rotating.Energy
open Set Function MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096

namespace ProfileCut

variable {a b : ℝ}
def profile (a b r : ℝ) := Real.smoothTransition ((b-r)/(b-a))

theorem smooth (a b : ℝ) : ContDiff ℝ (↑(⊤:ℕ∞)) (profile a b) := by
  exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

theorem left (hab : a < b) {r : ℝ} (h : r ≤ a) : profile a b r = 1 :=
  Real.smoothTransition.one_of_one_le ((le_div_iff₀ (by linarith : 0 < b-a)).mpr (by linarith))

theorem right (hab : a < b) {r : ℝ} (h : b ≤ r) : profile a b r = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

def base (a b : ℝ) (x : Plane) := profile a b ‖x‖

theorem small (hab : a < b) {x : Plane} (h : ‖x‖ < a) :
    base a b =ᶠ[𝓝 x] fun _ => 1 := by
  filter_upwards [continuous_norm.continuousAt.preimage_mem_nhds (gt_mem_nhds h)]
    with y hy using left hab (le_of_lt hy)

theorem large (hab : a < b) {x : Plane} (h : b < ‖x‖) :
    base a b =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [continuous_norm.continuousAt.preimage_mem_nhds (lt_mem_nhds h)]
    with y hy using right hab (le_of_lt hy)

theorem regular (ha : 0 < a) (hab : a < b) :
    ContDiff ℝ (↑(⊤:ℕ∞)) (base a b) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    exact contDiffAt_const.congr_of_eventuallyEq (small hab (by simpa using ha))
  exact (smooth a b).contDiffAt.comp x (contDiffAt_id.norm ℝ hx)

theorem compact (hab : a < b) : HasCompactSupport (base a b) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Plane) b)
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  exact le_of_not_gt fun h => hx (right hab h.le)

def mask (ha : 0 < a) (hab : a < b) : Mask where
  a := base a b
  smooth := regular ha hab
  growth := (compact hab).hasTemperateGrowth (regular ha hab)
  bounded := (regular ha hab).continuous.memLp_top_of_hasCompactSupport (compact hab) volume
  boundedD i := by
    have hc : ContDiff ℝ 1 (base a b) := (contDiff_infty.mp (regular ha hab)) 1
    have hd : Continuous (partialR i (base a b)) :=
      (hc.continuous_fderiv_apply (by simp)).comp (continuous_id.prodMk continuous_const)
    exact hd.memLp_top_of_hasCompactSupport ((compact hab).fderiv_apply ℝ _) volume

theorem away (ha : 0 < a) (hab : a < b) : (mask ha hab).Away (Shell.annulus a b) := by
  intro x hx
  change ‖x‖ ∉ Icc a b at hx
  rcases not_and_or.mp hx with h|h
  · exact ⟨1,small hab (lt_of_not_ge h)⟩
  exact ⟨0,large hab (lt_of_not_ge h)⟩

theorem gradient (ha : 0 < a) (hab : a < b) (e : Plane) (he : ‖e‖ = 1)
    {r : ℝ} (hr : 0 < r) (i : Fin 2) :
    partialR i (mask ha hab).a (r • e) = deriv (profile a b) r * e i := by
  let x := r • e
  have hxr : ‖x‖ = r := by simp [x,norm_smul,he,abs_of_pos hr]
  have hn : ‖x‖ ≠ 0 := hxr ▸ hr.ne'
  have h := (hasFDerivAt_id (𝕜 := ℝ) x).norm_sq.sqrt (pow_ne_zero 2 hn)
  simp only [Real.sqrt_sq (norm_nonneg _),id_eq] at h
  have hd := (((smooth a b).differentiable (by simp) ‖x‖).hasFDerivAt.comp x h)
  change fderiv ℝ (profile a b ∘ fun y : Plane => ‖y‖) x _ = _
  rw [hd.fderiv]
  simp [ContinuousLinearMap.comp_apply,innerSL_apply_apply,EuclideanSpace.inner_single_right,
    hxr,show x i = r * e i from rfl]
  field_simp

theorem direction (f : Wave 2) (e x : Plane) :
    fderiv ℝ f x e = ∑ i : Fin 2, e i • partialD i f x := by
  have h : ∑ i : Fin 2, e i • (EuclideanSpace.single i 1 : Plane) = e := by
    ext j
    fin_cases j <;> simp
  unfold partialD
  simp_rw [← map_smul,← map_sum,h]

theorem along (ha : 0 < a) (hab : a < b) (f : Wave 2) (e : Plane) (he : ‖e‖ = 1)
    {r : ℝ} (hr : 0 < r) :
    (mask ha hab).flow f (r • e) =
      deriv (profile a b) r * ⟪fderiv ℝ f (r • e) e,Complex.I * f (r • e)⟫ := by
  rw [Mask.flow,direction,sum_inner,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [gradient ha hab e he hr,real_inner_smul_left,mul_assoc]

end ProfileCut
end Rotating.Energy
#print axioms Rotating.Energy.ProfileCut.along
