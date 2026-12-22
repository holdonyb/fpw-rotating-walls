import WeakRegular
noncomputable section
namespace Rotating.Energy.Regular
open MeasureTheory Filter Topology Set Metric
open scoped ComplexConjugate RealInnerProductSpace
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096
variable {Ω : Set Plane}

def bump (i : ℕ) : ContDiffBump (0:Plane) :=
  ⟨1/((i:ℝ)+1),2*(1/((i:ℝ)+1)),by positivity,by linarith [show 0 < 1/((i:ℝ)+1) by positivity]⟩

theorem shrinks : Tendsto (fun i => (bump i).rOut) atTop (𝓝 0) := by
  simpa only [bump,mul_zero] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2

def kernel (i : ℕ) : Wave 2 := fun x => ((bump i).normed volume x : ℂ)
def moll (u : H Ω) (i : ℕ) := conv (density u) (kernel i)

theorem support_kernel (i : ℕ) (x : Plane) :
    tsupport (fun y => kernel i (x-y)) ⊆ closedBall x (bump i).rOut := by
  apply closure_minimal _ isClosed_closedBall
  intro y hy
  have he : x-y ∈ Function.support ((bump i).normed volume) := by
    intro h
    exact hy (by change kernel i (x-y) = 0; rw [kernel,h,Complex.ofReal_zero])
  rw [ContDiffBump.support_normed_eq,mem_ball,dist_zero_right] at he
  rw [mem_closedBall,dist_eq_norm_sub']
  exact he.le

theorem compact (i : ℕ) : HasCompactSupport (kernel i) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (bump i).rOut)
  intro y hy
  have he : y ∈ Function.support ((bump i).normed volume) := by
    intro h
    exact hy (by rw [kernel,h,Complex.ofReal_zero])
  rw [ContDiffBump.support_normed_eq] at he
  exact ball_subset_closedBall he

theorem smooth (i : ℕ) : ContDiff ℝ (↑(⊤:ℕ∞)) (kernel i) :=
  Complex.ofRealCLM.contDiff.comp (bump i).contDiff_normed

theorem smooth_moll (u : H Ω) (i : ℕ) : ContDiff ℝ 2 (moll u i) :=
  (compact i).contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℂ)
    (local_int u) (contDiff_infty.mp (smooth i) 2)

theorem equation (u : H Ω) (hu : helm Ω u = 0) (i : ℕ) (x : Plane)
    (hx : closedBall x (bump i).rOut ⊆ Ω) : lap (moll u i) x + moll u i x = 0 :=
  regular_test u hu (smooth i) (compact i) x ((support_kernel i x).trans hx)

theorem zero (u : H Ω) {S : Set Plane} (hs : MeasurableSet S)
    (hz : ∀ᵐ x ∂volume.restrict S, restrictValue Ω u x = 0)
    (i : ℕ) (x : Plane) (hx : closedBall x (bump i).rOut ⊆ S) : moll u i x = 0 := by
  rw [moll,conv,convolution_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [(ae_restrict_iff' hs).mp hz] with y hy
  change density u y * kernel i (x-y) = 0
  by_cases he : y ∈ S
  · rw [density,hy he,map_zero,zero_mul]
  have hn : y ∉ tsupport (fun z => kernel i (x-z)) := fun h => he (hx (support_kernel i x h))
  have hh := image_eq_zero_of_notMem_tsupport hn
  exact mul_eq_zero.mpr (Or.inr hh)

theorem converge (u : H Ω) :
    ∀ᵐ x ∂volume, Tendsto (fun i => moll u i x) atTop (𝓝 (density u x)) := by
  have h := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (φ := bump) (K := 2) shrinks (Eventually.of_forall fun _ => le_rfl) (local_int u)
  filter_upwards [h] with x hx
  refine hx.congr' (Eventually.of_forall fun i => ?_)
  dsimp only [moll,conv]
  rw [convolution_eq_swap,convolution_def]
  apply integral_congr_ae
  filter_upwards with y
  change (bump i).normed volume (x-y) • density u y = density u y * kernel i (x-y)
  rw [Complex.real_smul,mul_comm]
  rfl

end Rotating.Energy.Regular
#print axioms Rotating.Energy.Regular.converge
#print axioms Rotating.Energy.Regular.equation
