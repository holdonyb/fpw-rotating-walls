import PDETest
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section
namespace Rotating
open MeasureTheory Filter Topology Set Metric
variable {n : ℕ} {μ : Measure (Point n)} {f : Wave n} {S : Set (Point n)}
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
variable {g : Point n → F} {x : Point n}

def packet (μ : Measure (Point n)) (f : Wave n) (g : Point n → F) (x : Point n) : F :=
  ∫ y, f y • g (x-y) ∂μ

omit [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] in
theorem away_bound (hs : IsCompact S) (hx : x ∈ Sᶜ)
    (hg : ContinuousOn g {0}ᶜ) :
    ∃ U ∈ 𝓝 x, U ⊆ Sᶜ ∧ ∃ C : ℝ, ∀ y ∈ S, ∀ z ∈ U, ‖g (z-y)‖ ≤ C := by
  obtain ⟨δ,hδ,hu⟩ := nhds_basis_closedBall.mem_iff.mp (hs.isClosed.isOpen_compl.mem_nhds hx)
  have hd : ContinuousOn (fun p : Point n × Point n => g (p.1-p.2))
      (closedBall x δ ×ˢ S) := by
    apply hg.comp (continuous_fst.sub continuous_snd).continuousOn
    intro p hp
    exact sub_ne_zero.mpr (fun he => (hu hp.1) (he.symm ▸ hp.2))
  obtain ⟨C,hC⟩ := ((isCompact_closedBall x δ).prod hs).exists_bound_of_continuousOn hd
  exact ⟨_,closedBall_mem_nhds _ hδ,hu,C,fun y hy z hz => hC (z,y) ⟨hz,hy⟩⟩

omit [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] in
theorem away_measurable (hs : IsCompact S) (hy : ∀ᵐ y ∂μ, y ∈ S)
    (hx : x ∈ Sᶜ) (hg : ContinuousOn g {0}ᶜ) :
    AEStronglyMeasurable (fun y => g (x-y)) μ := by
  have hc : ContinuousOn (fun y => g (x-y)) S := by
    apply hg.comp (continuous_const.sub continuous_id).continuousOn
    exact fun y h => sub_ne_zero.mpr (fun he => hx (he.symm ▸ h))
  rw [← Measure.restrict_eq_self_of_ae_mem hy]
  exact hc.aestronglyMeasurable_of_isSeparable hs.measurableSet hs.isSeparable

omit [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] in
theorem away_integrable (hs : IsCompact S) (hy : ∀ᵐ y ∂μ, y ∈ S) (hf : Integrable f μ)
    (hx : x ∈ Sᶜ) (hg : ContinuousOn g {0}ᶜ) :
    Integrable (fun y => f y • g (x-y)) μ := by
  obtain ⟨U,hU,_,C,hC⟩ := away_bound hs hx hg
  apply (hf.norm.mul_const C).mono'
    (hf.aestronglyMeasurable.smul (away_measurable hs hy hx hg))
  filter_upwards [hy] with y h
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hC _ h _ (mem_of_mem_nhds hU)) (norm_nonneg _)

omit [IsScalarTower ℝ ℂ F] in
theorem away_continuous (hs : IsCompact S) (hy : ∀ᵐ y ∂μ, y ∈ S) (hf : Integrable f μ)
    (hg : ContinuousOn g {0}ᶜ) : ContinuousOn (packet μ f g) Sᶜ := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  obtain ⟨U,hU,hsub,C,hC⟩ := away_bound hs hx hg
  unfold packet
  refine continuousAt_of_dominated ?_ ?_ (hf.norm.mul_const C) ?_
  · filter_upwards [hU] with z hz
    exact (away_integrable hs hy hf (hsub hz) hg).aestronglyMeasurable
  · filter_upwards [hU] with z hz
    filter_upwards [hy] with y h
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hC _ h _ hz) (norm_nonneg _)
  · filter_upwards [hy] with y h
    have hxy : x-y ≠ 0 := sub_ne_zero.mpr (fun he => hx (he.symm ▸ h))
    have hc := hg.continuousAt (compl_singleton_mem_nhds hxy)
    exact continuousAt_const.smul (hc.comp (f := fun z => z-y) (continuousAt_id.sub continuousAt_const))

theorem away_deriv (hs : IsCompact S) (hy : ∀ᵐ y ∂μ, y ∈ S) (hf : Integrable f μ)
    (hx : x ∈ Sᶜ) (hg : DifferentiableOn ℝ g {0}ᶜ) (hd : ContinuousOn (fderiv ℝ g) {0}ᶜ) :
    HasFDerivAt (packet μ f g) (packet μ f (fderiv ℝ g) x) x := by
  obtain ⟨U,hU,hsub,C,hC⟩ := away_bound hs hx hd
  unfold packet
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun z y => f y • fderiv ℝ g (z-y)) hU _
    (away_integrable hs hy hf hx hg.continuousOn)
    (away_integrable hs hy hf hx hd).aestronglyMeasurable _ (hf.norm.mul_const C)
  · filter_upwards [hy] with y h
    intro z hz
    have hxy : z-y ≠ 0 := sub_ne_zero.mpr (fun he => hsub hz (he.symm ▸ h))
    have h1 := (hg.differentiableAt (compl_singleton_mem_nhds hxy)).hasFDerivAt
    have h2 := (h1.comp z ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const y)).const_smul (f y)
    simpa only [id_eq,ContinuousLinearMap.comp_id] using! h2
  · filter_upwards [hU] with z hz
    exact (away_integrable hs hy hf (hsub hz) hg.continuousOn).aestronglyMeasurable
  · filter_upwards [hy] with y h
    intro z hz
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hC _ h _ hz) (norm_nonneg _)


theorem away_smooth (hs : IsCompact S) (hy : ∀ᵐ y ∂μ, y ∈ S) (hf : Integrable f μ)
    (j : ℕ) (hg : ContDiffOn ℝ j g {0}ᶜ) : ContDiffOn ℝ j (packet μ f g) Sᶜ := by
  induction j generalizing F with
  | zero =>
    simp only [Nat.cast_zero,contDiffOn_zero] at *
    exact away_continuous hs hy hf hg
  | succ j ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen isOpen_compl_singleton] at hg
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen hs.isClosed.isOpen_compl]
    have hder (x : Point n) (hx : x ∈ Sᶜ) := away_deriv hs hy hf hx hg.1 hg.2.2.continuousOn
    refine ⟨fun x hx => (hder x hx).differentiableAt.differentiableWithinAt,by simp,?_⟩
    exact (ih hg.2.2).congr fun x hx => (hder x hx).fderiv

end Rotating
#print axioms Rotating.away_smooth
