import Stage
noncomputable section
namespace Rotating.Energy.Coordinates
open Set Filter Topology Metric MeasureTheory Shell Weak Mask
open scoped RealInnerProductSpace ENNReal
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 65000
set_option synthInstance.maxSize 4096

structure ProperMove (F : Plane ≃ₜ Plane) : Prop where
  forward : ContDiff ℝ 1 F
  back : ContDiff ℝ 1 F.symm
  fixed : ∃ A : ℝ, ∀ x, A ≤ ‖x‖ → F x = x

namespace ProperMove
variable {F : Plane ≃ₜ Plane} (h : ProperMove F)
include h

theorem inv : ProperMove F.symm := by
  obtain ⟨A,ha⟩ := h.fixed
  exact ⟨h.back,h.forward,A,fun x hx => F.symm_apply_eq.mpr (ha x hx).symm⟩

theorem upper {Y : Type} [NormedAddCommGroup Y] (g : Plane → Y) (hc : Continuous g)
    (c : Y) (hv : ∀ x, (F : Plane → Plane) =ᶠ[𝓝 x] id → g x = c) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, ‖g x‖ ≤ C := by
  obtain ⟨A,ha⟩ := h.fixed
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:Plane) A).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max M (‖c‖+1),(by positivity : 0 < ‖c‖+1).trans_le (le_max_right ..),fun x => ?_⟩
  by_cases hx : ‖x‖ ≤ A
  · exact (hM x (mem_closedBall_zero_iff.mpr hx)).trans (le_max_left ..)
  have he : (F : Plane → Plane) =ᶠ[𝓝 x] id := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds (not_le.mp hx))] with y hy
    exact ha _ (le_of_lt hy)
  rw [hv x he]
  exact (le_add_of_nonneg_right zero_le_one).trans (le_max_right ..)

theorem bound : ∃ C : ℝ, 0 < C ∧ ∀ x, J F x ≤ C := by
  obtain ⟨M,hm,hM⟩ := h.upper (J F) (continuous_J h.forward)
    |(ContinuousLinearMap.id ℝ Plane).det| (fun x he => by rw [J,he.fderiv_eq,fderiv_id])
  exact ⟨M,hm,fun x => (le_abs_self _).trans (hM x)⟩

theorem density : ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ⊤ ∧ Measure.map F volume ≤ C • volume := by
  obtain ⟨M,hm,hM⟩ := h.inv.bound
  refine ⟨ENNReal.ofReal M,(ENNReal.ofReal_pos.mpr hm).ne',ENNReal.ofReal_ne_top,?_⟩
  apply Measure.le_iff.mpr
  intro s hs
  have he : F ⁻¹' s = F.symm '' s := by
    ext x
    constructor
    · exact fun hx => ⟨F x,hx,F.symm_apply_apply x⟩
    rintro ⟨y,hy,rfl⟩
    simpa using hy
  rw [Measure.map_apply F.continuous.measurable hs,he,Measure.smul_apply,smul_eq_mul,
    ← lintegral_abs_det_fderiv_eq_addHaar_image (f' := fderiv ℝ F.symm) volume hs
      (fun x _ => (h.back.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt)
      F.symm.injective.injOn,← setLIntegral_const]
  exact lintegral_mono (fun x => ENNReal.ofReal_le_ofReal (hM x))

theorem coeff (i j : Fin 2) : ∃ c : Coef, ⇑c =ᵐ[volume] fun x => mat F x i j := by
  have hc : Continuous (fun x => mat F x i j) :=
    (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).continuous.comp
      ((h.forward.continuous_fderiv_apply (by simp)).comp (continuous_id.prodMk continuous_const))
  obtain ⟨C,_,hC⟩ := h.upper _ hc (axis j i) (fun x he => by rw [mat,he.fderiv_eq,fderiv_id];rfl)
  have hm : MemLp (fun x => mat F x i j) ∞ volume :=
    memLp_top_of_bound hc.aestronglyMeasurable C (Eventually.of_forall hC)
  exact ⟨hm.toLp _,hm.coeFn_toLp⟩

end ProperMove
end Rotating.Energy.Coordinates
#print axioms Rotating.Energy.Coordinates.ProperMove.density
#print axioms Rotating.Energy.Coordinates.ProperMove.coeff
