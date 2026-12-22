import EnergyLow
noncomputable section
namespace Rotating.Energy
open MeasureTheory Metric Filter Topology Set SchwartzMap FourierTransform LineDeriv
open scoped Real RealInnerProductSpace

def value : Smooth →L[ℝ] Square := toLpCLM ℝ ℂ 2 volume

def grad (i : Fin 2) : Smooth →L[ℝ] Square :=
  value.comp (lineDerivOpCLM ℝ Smooth (EuclideanSpace.single i (1:ℝ) : Plane))

theorem finite_scale {ε : ℝ} (hε : 0 < ε) :
    ∃ R a : ℝ, 0 < R ∧ 0 < a ∧
      volume.real (closedBall (0 : Plane) R) * (R^2 * a^2) + 32 < R^2 * ε^2 := by
  let R := 10 / ε
  have hR : 0 < R := by unfold R; positivity
  have h0 : 32 < R^2 * ε^2 := by
    rw [← mul_pow, show R * ε = 10 from div_mul_cancel₀ _ hε.ne']
    norm_num
  let c := volume.real (closedBall (0 : Plane) R)
  have ht : Continuous (fun a : ℝ => c * (R^2 * a^2) + 32) := by fun_prop
  have h := (ht.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto.eventually_lt_const
    (show c * (R^2 * (0:ℝ)^2) + 32 < R^2 * ε^2 by simpa using h0)
  obtain ⟨a,ha',ha⟩ := (h.and (eventually_mem_nhdsWithin)).exists
  exact ⟨R,a,hR,ha,ha'⟩

theorem smooth_total {K : Set Plane} (hK : IsCompact K) (A : Set Smooth)
    (hs : ∀ f ∈ A, tsupport f ⊆ K)
    (hb : ∀ f ∈ A, ‖value f‖ ≤ 2)
    (hd : ∀ f ∈ A, ∀ i, ‖grad i f‖ ≤ 2) : TotallyBounded (value '' A) := by
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  obtain ⟨R,a,hR,ha,hε'⟩ := finite_scale hε
  obtain ⟨T,hT,ht,hcov⟩ := finite_approx_of_totallyBounded (low_total R hK A hs hb) a ha
  have ht' : ∀ t : T, ∃ f ∈ A, window R f = t.val := fun t => hT t.property
  choose g hg he using ht'
  letI := ht.fintype
  refine ⟨range (fun t => value (g t)),finite_range _,?_⟩
  rintro _ ⟨f,hf,rfl⟩
  obtain ⟨t,ht0,hft⟩ := mem_iUnion₂.mp (hcov (mem_image_of_mem _ hf))
  let y : T := ⟨t,ht0⟩
  refine mem_iUnion₂.mpr ⟨value (g y),mem_range_self y,?_⟩
  have hl (x) (hx : x ∈ closedBall (0:Plane) R) : ‖𝓕 (f - g y) x‖ ≤ a := by
    change ‖fourierCLM ℂ Smooth (f-g y) x‖ ≤ a
    rw [map_sub, sub_apply]
    have h : dist (window R f) (window R (g y)) < a := by rw [he y]; exact hft
    rw [dist_eq_norm] at h
    exact ((window R f - window R (g y)).norm_coe_le_norm ⟨x,hx⟩).trans h.le
  have hi (i : Fin 2) : ‖grad i (f-g y)‖^2 ≤ 16 := by
    rw [map_sub]
    have h := (norm_sub_le (grad i f) (grad i (g y))).trans
      (add_le_add (hd f hf i) (hd _ (hg y) i))
    nlinarith [norm_nonneg (grad i f - grad i (g y))]
  have hv : R^2 * ‖value (f-g y)‖^2 < R^2 * ε^2 :=
    (cutoff_estimate _ hR hl).trans_lt
      ((add_le_add le_rfl (show _ ≤ (32:ℝ) from (add_le_add (hi 0) (hi 1)).trans
        (by norm_num))).trans_lt hε')
  rw [mem_ball,dist_eq_norm,← map_sub]
  exact lt_of_not_ge (fun h => hv.not_ge (by gcongr))

end Rotating.Energy
#print axioms Rotating.Energy.smooth_total
