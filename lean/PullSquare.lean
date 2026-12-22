import LiftGraph
noncomputable section
namespace Rotating.Energy.Coordinates
open Set MeasureTheory Filter Topology Metric Pull Meridian Mask Incident
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096
variable {F : Plane ≃ₜ Plane} {V : Set Plane} {w : Wave 2}

theorem square_of_local (hv : MeasurableSet V) (h : MemLp w 2 (volume.restrict V)) :
    ∃ field : Square, ⇑field =ᵐ[volume.restrict V] w := by
  have he : MemLp (V.indicator w) 2 volume := (memLp_indicator_iff_restrict hv).mpr h
  refine ⟨he.toLp _,?_⟩
  filter_upwards [ae_restrict_of_ae he.coeFn_toLp,ae_restrict_mem hv] with x hx hy
  rw [hx,indicator_of_mem hy]

theorem push_local (hF : ContDiff ℝ 1 F) (hv : MeasurableSet V) (hb : Bornology.IsBounded V)
    (u : Square) (hw : AEStronglyMeasurable w (volume.restrict V)) (he : ∀ᵐ x, F x ∈ V → u x = w (F x)) :
    MemLp w 2 (volume.restrict V) := by
  have hm : MeasurableSet (F ⁻¹' V) := F.continuous.measurable hv
  have hk : IsCompact (F.symm '' closure V) := hb.isCompact_closure.image F.symm.continuous
  have hs : F ⁻¹' V ⊆ F.symm '' closure V := fun x hx =>
    ⟨F x,subset_closure hx,F.symm_apply_apply x⟩
  have hu : Integrable (fun x => ‖u x‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp u).1).mp (Lp.memLp u)
  have hi := IntegrableOn.continuousOn_mul_of_subset (continuous_J hF).continuousOn
    hu.integrableOn hk hm hs
  apply (memLp_two_iff_integrable_sq_norm hw).mpr
  change IntegrableOn (fun x => ‖w x‖ ^ 2) V volume
  rw [← image_preimage_eq_of_subset (f := F) (show V ⊆ range F by rw [F.surjective.range_eq]; exact subset_univ _)]
  apply (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul (f := F) (f' := fderiv ℝ F)
    volume hm (fun x _ => (hF.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt)
      F.injective.injOn _).mpr
  apply Integrable.congr hi
  filter_upwards [ae_restrict_of_ae he,ae_restrict_mem hm] with x hx hx'
  rw [hx hx']
  rfl

theorem local_squares (hF : ContDiff ℝ 1 F) (hv : MeasurableSet V) (hb : Bornology.IsBounded V)
    (u : Square) (hw : AEStronglyMeasurable w (volume.restrict V)) (he : ∀ᵐ x, F x ∈ V → u x = w (F x))
    (n : ℕ) {R : ℝ} (pos : ∀ x ∈ closure V, 0 < R+x 1) :
    ∃ field pot : Square, ⇑field =ᵐ[volume.restrict V] w ∧
      ⇑pot =ᵐ[volume.restrict V] force n R w := by
  have h := push_local hF hv hb u hw he
  have hc := force_cont n (continuousOn_const (c := (1:ℂ))) pos
  have hp : MemLp (force n R w) 2 (volume.restrict V) := by
    have hm : AEStronglyMeasurable (force n R w) (volume.restrict V) := by
      have hh := ((hc.mono subset_closure).aestronglyMeasurable (μ := volume) hv).mul hw
      simpa only [force,Pi.mul_def,mul_one] using! hh
    apply (memLp_two_iff_integrable_sq_norm hm).mpr
    have hi : IntegrableOn (fun x => ‖w x‖ ^ 2) V volume :=
      (memLp_two_iff_integrable_sq_norm h.1).mp h
    have hg := IntegrableOn.continuousOn_mul_of_subset (hc.norm.pow 2) hi
      hb.isCompact_closure hv subset_closure
    apply Integrable.congr hg
    exact Eventually.of_forall fun x => by simp [force,mul_pow]
  obtain ⟨field,hf⟩ := square_of_local hv h
  obtain ⟨pot,hq⟩ := square_of_local hv hp
  exact ⟨field,pot,hf,hq⟩

end Rotating.Energy.Coordinates
#print axioms Rotating.Energy.Coordinates.local_squares
