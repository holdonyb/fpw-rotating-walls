import TraceZero

noncomputable section
namespace Rotating.TraceReader.Coordinates
open MeasureTheory Energy Filter Set Topology FPW Circle Energy.Mask
open scoped Real ENNReal
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096
variable {Ω : Set Plane} {L : ℝ} {b : Coordinates (2*L)} {d : ℝ × Angle → Plane}

def curve (h : Collar b Ω d) (u : H Ω) (x : ℝ) : StripEndpoint :=
  TraceReader.read h.pos (b.sources Ω u) (projIcc 0 _ h.pos.le x)

theorem curve_cont (h : Collar b Ω d) (u : H Ω) : Continuous (curve h u) :=
  (TraceReader.read h.pos (b.sources Ω u)).continuous.comp continuous_projIcc

theorem curve_zero (h : Collar b Ω d) (u : H Ω) : curve h u 0 = 0 := by
  unfold curve
  rw [projIcc_of_mem _ (left_mem_Icc.mpr h.pos.le)]
  exact initial_zero h u

/-- The integrated path agrees with the angular L² slices even in the
absence of any continuous extension of the physical field to the wall. -/
theorem curve_ae (h : Collar b Ω d) (u : H Ω) :
    ∀ᵐ x : ℝ, x ∈ Ioo 0 (2*L) → analyze (b.values Ω u) x = curve h u x := by
  let M := analyze.comp (b.values Ω)
  refine graph_induction (p := fun v => ∀ᵐ x : ℝ, x ∈ Ioo 0 (2*L) → M v x = curve h v x)
    (IsSeqClosed.isClosed ?_) ?_ u
  · intro v w hv hw
    obtain ⟨ns,hns,ha⟩ :=
      (tendstoInMeasure_of_tendsto_Lp ((M.continuous.tendsto w).comp hw)).exists_seq_tendsto_ae
    have hb : ∀ᵐ x : ℝ, ∀ i : ℕ, x ∈ Ioo 0 (2*L) → M (v (ns i)) x = curve h (v (ns i)) x :=
      ae_all_iff.mpr (fun i => hv _)
    filter_upwards [ha,hb] with x hx he hm
    have hc : Continuous (fun y : H Ω => curve h y x) :=
      (continuous_eval_const _).comp ((TraceReader.read h.pos).continuous.comp
        (b.sources Ω).continuous)
    apply tendsto_nhds_unique hx
    exact (hc.continuousAt.tendsto.comp (hw.comp hns.tendsto_atTop)).congr
      (fun i => (he i hm).symm)
  intro f hf
  let U : Function2 := fun x t => f (b.P (x,t))
  let D : Function2 := fun x t => fderiv ℝ f (b.P (x,t)) (d (x,t))
  have hu : ContinuousOn (Function.uncurry U) (closedRegion (2*L)) :=
    f.continuous.comp_continuousOn h.cont
  have hd : ContinuousOn (Function.uncurry D) (region (2*L)) :=
    ((f.smooth 1).continuous_fderiv_apply (by simp)).comp_continuousOn
      ((h.cont.mono (Set.prod_mono Ioo_subset_Icc_self (Subset.refl _))).prodMk h.velocity)
  have hx (x) (hx : x ∈ Ioo 0 (2*L)) (t : ℝ) : HasDerivAt (fun y => U y t) (D x t) x :=
    ((f.smooth 1).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt x
      (h.radial (x,t) ⟨hx,trivial⟩)
  have hp (x) (_ : x ∈ Icc 0 (2*L)) : Function.Periodic (U x) (2*π) := by
    intro t
    simp [U,Angle]
  have hg (i : Fin 2) : ∀ᵐ z, z ∈ (univ : Set Plane) →
      derivative Ω i (ofSmooth f hf) z = partialD i f z := by
    have he := value_ae (diff i f)
    rw [diff_apply] at he
    exact he.mono fun _ hz _ => hz
  obtain ⟨r,hr,he⟩ := physical Ω b (ofSmooth f hf) f univ d (fun _ _ => trivial) h.speed
    h.radial (fun x _ => (f.smooth 1).differentiable (by simp) x)
    ((value_ae f).mono fun _ hz _ => hz) hg hu hd hx hp (fun _ _ _ => rfl)
  obtain ⟨hc,F,G,ef,eg,hF,hG⟩ := hr
  have hv : Slices (2*L) (b.values Ω (ofSmooth f hf)) U := by
    have hV : ∀ᵐ z ∂StripMeasure, z ∈ band (2*L) →
        b.values Ω (ofSmooth f hf) z = f (b.P z) := by
      filter_upwards [b.pull_eq (restrictValue Ω (ofSmooth f hf)),b.on_plane (value_ae f)]
        with z hz hz' hm
      change b.pull (restrictValue Ω (ofSmooth f hf)) z = _
      rw [hz,indicator_of_mem hm]
      exact hz' hm
    filter_upwards [Measure.ae_ae_of_ae_prod hV] with x hx hm
    exact ⟨fun t => f (b.P (x,t)),fun _ => rfl,hx.mono fun _ h' => h' ⟨hm,trivial⟩⟩
  filter_upwards [analyze_eq (b.values Ω (ofSmooth f hf)),hv.coeffs] with x hx hx' hm
  have hi := Ioo_subset_Icc_self hm
  have ht : curve h (ofSmooth f hf) x = r x := by
    unfold curve
    rw [projIcc_of_mem _ hi]
    exact read_eq h.pos _ _ _ F G ef eg hc hF hG ⟨x,hi⟩
  rw [ht]
  exact lp.ext (funext fun j => ((hx j).trans (hx' hm j)).trans (he x hi j).symm)

theorem curve_modes (h : Collar b Ω d) (u : H Ω)
    {U : Function2} (hc : ContinuousOn (Function.uncurry U) (region (2*L)))
    (hp : ∀ x ∈ Ioo 0 (2*L), Function.Periodic (U x) (2*π))
    (hv : Slices (2*L) (b.values Ω u) U) :
    ∀ x ∈ Ioo 0 (2*L), ∀ j, curve h u x j = mode U j x := by
  obtain ⟨r,hr,he⟩ := continuous_modes hc hp
  have ha : curve h u =ᵐ[volume.restrict (Ioo 0 (2*L))] r := by
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    filter_upwards [curve_ae h u,analyze_eq (b.values Ω u),hv.coeffs] with x hx hh hx' hm
    rw [← hx hm]
    exact lp.ext (funext fun j => ((hh j).trans (hx' hm j)).trans (he x hm j).symm)
  have ht := Measure.eqOn_open_of_ae_eq ha isOpen_Ioo (curve_cont h u).continuousOn hr
  intro x hx
  rw [ht hx]
  exact he x hx

theorem field_slices {Z : Set Plane} {F : Wave 2} {U : Function2} (u : H Ω)
    (hz : ∀ z ∈ band (2*L), b.P z ∈ Z)
    (hval : ∀ᵐ z, z ∈ Z → restrictValue Ω u z = F z)
    (he : ∀ x ∈ Ioo 0 (2*L), ∀ t : ℝ, F (b.P (x,t)) = U x t) :
    Slices (2*L) (b.values Ω u) U := by
  have hV : ∀ᵐ z ∂StripMeasure, z ∈ band (2*L) → b.values Ω u z = F (b.P z) := by
    filter_upwards [b.pull_eq (restrictValue Ω u),b.on_plane hval] with z h h' hmem
    change b.pull (restrictValue Ω u) z = _
    rw [h,indicator_of_mem hmem]
    exact h' hmem (hz z hmem)
  filter_upwards [Measure.ae_ae_of_ae_prod hV] with x hx hm
  exact ⟨fun t => F (b.P (x,t)),he x hm,hx.mono fun _ h' => h' ⟨hm,trivial⟩⟩

end Rotating.TraceReader.Coordinates
#print axioms Rotating.TraceReader.Coordinates.curve_modes
