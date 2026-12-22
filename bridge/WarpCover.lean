import WarpTube
noncomputable section
namespace Rotating.Shape
open Set Filter Topology Metric FPW FPW.ModeBanach FPW.CenterParameters
open Energy Energy.Meridian Energy.PlaneTransfer Energy.ProfileCut
open scoped Real
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 76000
set_option synthInstance.maxSize 4096

namespace Layout
variable (l : Layout)

variable {r : ℝ} {q : Params} {u : Space} {t : ℝ}

theorem border (q : Params) (hr : 0 < r) (i : l.Index) :
    frontier (l.disk q r i) = range (place q ∘ circleMap (l.origin i) (l.rad r i)) := by
  rw [range_comp,range_circleMap,abs_of_pos (l.rad_pos hr i),disk,panel,
    ← (place q).image_frontier,frontier_ball _ (l.rad_pos hr i).ne']

theorem rim_part {y : Plane} (h : y ∈ frontier (l.body q r)) :
    ∃ i, y ∈ frontier (l.disk q r i) := by
  rw [body_eq] at h
  have hc := frontier_subset_closure h
  rw [closure_iUnion_of_finite] at hc
  obtain ⟨i,hi⟩ := mem_iUnion.mp hc
  exact ⟨i,hi,fun hx => h.2 (interior_mono (subset_iUnion _ i) hx)⟩

theorem ray_formula (i : l.Index) (x θ : ℝ) :
    l.ray i x θ = circleMap (l.origin i) (l.rad a i * Real.exp x) θ := by
  rw [ray,TraceReader.LogMap.spir,TraceReader.LogMap.unit_real,circleMap,wallPhase,
    Complex.ofReal_mul,Complex.ofReal_exp]

theorem ray_fill (i : l.Index) {z : ℂ}
    (hlo : l.rad a i ≤ dist z (l.origin i))
    (hhi : dist z (l.origin i) ≤ l.rad a i * Real.exp (l.gap i)) :
    ∃ x ∈ Icc 0 (l.gap i), ∃ θ, l.ray i x θ = z := by
  let d := dist z (l.origin i)
  have hp := l.rad_pos ha i
  have hd : 0 < d := hp.trans_le hlo
  let x := Real.log (d / l.rad a i)
  have hy : l.rad a i * Real.exp x = d := by
    unfold x; rw [Real.exp_log (div_pos hd hp),mul_div_cancel₀ _ hp.ne']
  have hx : x ∈ Icc 0 (l.gap i) := by
    refine ⟨Real.log_nonneg ((one_le_div hp).mpr hlo),Real.exp_le_exp.mp ?_⟩
    exact le_of_mul_le_mul_left (hy.le.trans hhi) hp
  refine ⟨x,hx,?_⟩
  have hi : z ∈ range (circleMap (l.origin i) d) := by
    rw [range_circleMap,abs_of_pos hd];exact mem_sphere.mpr rfl
  obtain ⟨θ,hθ⟩ := hi
  exact ⟨θ,by rw [ray_formula,hy,hθ]⟩

variable {X : Type} [TopologicalSpace X] {z : X} {D : Set X}

theorem cover_panel (hq : Valid ((u,t),0)) (H : X ≃ₜ Plane)
    (hD : D = H ⁻¹' l.body ((u,t),0) a) (hz : z ∈ frontier D) :
    ∃ i, ∀ᶠ y in 𝓝[Dᶜ] z, ∃ x ∈ Icc 0 (l.gap i), ∃ θ, (l.surf u t i).P x θ = H y := by
  subst D
  rw [← H.preimage_frontier,mem_preimage] at hz
  obtain ⟨i,hi⟩ := l.rim_part hz
  let f := (place ((u,t),0)).symm ∘ H
  have he : dist (f z) (l.origin i) = l.rad a i := by
    rw [disk,panel,(place _).image_eq_preimage_symm,← (place _).symm.preimage_frontier,
      frontier_ball _ (l.rad_pos ha i).ne'] at hi
    exact mem_sphere.mp hi
  have hh : dist (f z) (l.origin i) < l.rad a i * Real.exp (l.gap i) := by
    rw [he]
    exact lt_mul_of_one_lt_right (l.rad_pos ha _) (Real.one_lt_exp_iff.mpr (l.gap_pos i))
  have hc : Continuous f := (place _).symm.continuous.comp H.continuous
  refine ⟨i,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    ((hc.dist continuous_const).continuousAt.eventually (gt_mem_nhds hh))] with y hy hhi
  have hlo : l.rad a i ≤ dist (f y) (l.origin i) := by
    by_contra! h
    apply hy
    rw [mem_preimage,body_eq]
    exact mem_iUnion.mpr ⟨i,by rw [disk,(place _).image_eq_preimage_symm];exact mem_ball.mpr h⟩
  obtain ⟨x,hx,θ,hθ⟩ := l.ray_fill i hlo (le_of_lt hhi)
  refine ⟨x,hx,θ,?_⟩
  rw [l.surf_eq hq i ⟨hx.1,by linarith [hx.1,hx.2]⟩,hθ]
  exact (place _).apply_symm_apply _

end Layout
end Rotating.Shape
#print axioms Rotating.Shape.Layout.cover_panel
