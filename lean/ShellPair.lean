import ShellTransfer

noncomputable section
namespace Rotating.Shell
open Filter Topology Set Real MeasureTheory

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [MeasurableSpace Y] [OpensMeasurableSpace Y] {μ : Measure Y}

theorem product_integrable (f : Lp ℂ 1 μ) (g : C(Y,ℂ)) :
    Integrable (fun y => g y * f y) μ :=
  (L1.integrable_coeFn f).bdd_mul g.continuous.aestronglyMeasurable
    (Eventually.of_forall g.norm_coe_le_norm)

def pairing (μ : Measure Y) : Lp ℂ 1 μ →L[ℝ] C(Y,ℂ) →L[ℝ] ℂ := by
  let val := fun (f : Lp ℂ 1 μ) (g : C(Y,ℂ)) => ∫ y, g y * f y ∂μ
  refine (LinearMap.mk₂ ℝ val ?_ ?_ ?_ ?_).mkContinuous₂ 1 ?_
  · intro f h g
    unfold val
    rw [← integral_add (product_integrable f g) (product_integrable h g)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add f h] with y hy
    rw [hy,Pi.add_apply,mul_add]
  · intro c f g
    unfold val
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c f] with y hy
    rw [hy,Pi.smul_apply]
    simp [Complex.real_smul,mul_left_comm]
  · intro f g h
    unfold val
    rw [← integral_add (product_integrable f g) (product_integrable f h)]
    simp only [ContinuousMap.add_apply,add_mul]
  · intro c f g
    unfold val
    rw [← integral_smul]
    simp only [ContinuousMap.smul_apply,smul_mul_assoc]
  · intro f g
    unfold val
    apply le_trans (norm_integral_le_of_norm_le ((L1.integrable_coeFn f).norm.const_mul ‖g‖) _)
    · rw [integral_const_mul,one_mul,L1.norm_eq_integral_norm,mul_comm]
    · filter_upwards with y
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (g.norm_coe_le_norm y) (norm_nonneg _)

variable {X E : Type*} [TopologicalSpace X] [CompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def returnMap (B : E →L[ℝ] Lp ℂ 1 μ) : C(X × Y,ℂ) →L[ℝ] E →L[ℝ] C(X,ℂ) :=
  -(transfer (X := X) ((pairing μ).comp B))

theorem return_integral (B : E →L[ℝ] Lp ℂ 1 μ) (K : C(X × Y,ℂ)) (u : E) (x : X) :
    returnMap B K u x = -(∫ y, K (x,y) * B u y ∂μ) := rfl

theorem actual_return (S : Bands X Y) {n : ℕ} (hn : 3 ≤ n) (B : E →L[ℝ] Lp ℂ 1 μ) :
    Tendsto (fun R => returnMap B (curved S hn R)) atTop (𝓝 (returnMap B (flat S))) :=
  (transfer_limit S hn ((pairing μ).comp B)).neg

end Rotating.Shell
#print axioms Rotating.Shell.actual_return