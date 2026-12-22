import TracePath
noncomputable section
namespace Rotating.TraceReader
open MeasureTheory Energy Filter Set FPW Circle
open scoped Real ENNReal
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096

abbrev StripMeasure := (volume : Measure ℝ).prod angular
def band (T : ℝ) : Set (ℝ × Angle) := Ioo 0 T ×ˢ univ
theorem measurable_band (T : ℝ) : MeasurableSet (band T) :=
  measurableSet_Ioo.prod MeasurableSet.univ

/-- The fixed map into the reference plane. The domination bound is only
on the open cylinder. It is independent of later changes of parameters. -/
structure Coordinates (T : ℝ) where
  P : ℝ × Angle → Plane
  measurable : Measurable P
  C : ℝ≥0∞
  positive : C ≠ 0
  finite : C ≠ ⊤
  density : Measure.map P (StripMeasure.restrict (band T)) ≤ C • volume
  speed : Fin 2 → Lp ℝ ∞ StripMeasure

namespace Coordinates
variable {T : ℝ} (p : Coordinates T)

theorem mapped (f : Square) :
    MemLp f 2 (Measure.map p.P (StripMeasure.restrict (band T))) :=
  ((Lp.memLp f).smul_measure p.finite).mono_measure p.density

theorem on_band (f : Square) : MemLp ((band T).indicator (⇑f ∘ p.P)) 2 StripMeasure :=
  (memLp_indicator_iff_restrict (measurable_band T)).mpr
    ((memLp_map_measure_iff (p.mapped f).aestronglyMeasurable p.measurable.aemeasurable).mp
      (p.mapped f))

def pull (f : Square) : CylinderData := (p.on_band f).toLp _

theorem pull_eq (f : Square) :
    ⇑(p.pull f) =ᵐ[StripMeasure] (band T).indicator (⇑f ∘ p.P) :=
  (p.on_band f).coeFn_toLp

theorem on_plane {Q : Plane → Prop} (h : ∀ᵐ z, Q z) :
    ∀ᵐ z ∂StripMeasure, z ∈ band T → Q (p.P z) := by
  have hm : Measure.QuasiMeasurePreserving p.P (StripMeasure.restrict (band T)) volume := by
    refine ⟨p.measurable,(Measure.absolutelyContinuous_of_le p.density).trans ?_⟩
    intro s hs
    simp [Measure.smul_apply,hs]
  exact (ae_restrict_iff' (measurable_band T)).mp (hm.ae h)

def transfer : Square →L[ℝ] CylinderData := by
  let B : Square →ₗ[ℝ] CylinderData := {
    toFun := p.pull
    map_add' := by
      intro f g
      apply Lp.ext
      filter_upwards [p.pull_eq (f+g),Lp.coeFn_add (p.pull f) (p.pull g),p.pull_eq f,
        p.pull_eq g,p.on_plane (Lp.coeFn_add f g)] with z hf h h₁ h₂ he
      change p.pull (f+g) z = (p.pull f + p.pull g) z
      rw [hf,h,Pi.add_apply,h₁,h₂]
      by_cases hz : z ∈ band T
      · simpa only [indicator_of_mem hz,Function.comp_apply,Pi.add_apply,Pi.smul_apply] using he hz
      · simp [hz]
    map_smul' := by
      intro c f
      apply Lp.ext
      filter_upwards [p.pull_eq (c • f),Lp.coeFn_smul c (p.pull f),p.pull_eq f,
        p.on_plane (Lp.coeFn_smul c f)] with z hf h h₁ he
      change p.pull (c • f) z = (c • p.pull f) z
      rw [hf,h,Pi.smul_apply,h₁]
      by_cases hz : z ∈ band T
      · simpa only [indicator_of_mem hz,Function.comp_apply,Pi.add_apply,Pi.smul_apply] using he hz
      · simp [hz] }
  apply B.mkContinuous ((p.C ^ (1/(2:ℝ≥0∞)).toReal).toReal)
  intro f
  change ‖(p.on_band f).toLp _‖ ≤ _
  rw [Lp.norm_toLp,eLpNorm_indicator_eq_eLpNorm_restrict (measurable_band T),
    ← eLpNorm_map_measure (p.mapped f).aestronglyMeasurable p.measurable.aemeasurable,
    Lp.norm_def,← ENNReal.toReal_mul]
  apply ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg p.finite) (Lp.memLp f).2.ne)
  exact (eLpNorm_mono_measure f p.density).trans_eq
    (eLpNorm_smul_measure_of_ne_zero p.positive f 2 volume)

variable (Ω : Set Plane)
def values : H Ω →L[ℝ] CylinderData := p.transfer.comp (restrictValue Ω)

def velocity (i : Fin 2) : H Ω →L[ℝ] CylinderData :=
  ((ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)).holderL StripMeasure ∞ 2 2
    (p.speed i)).comp (p.transfer.comp (derivative Ω i))

def dx : H Ω →L[ℝ] CylinderData := p.velocity Ω 0 + p.velocity Ω 1

theorem velocity_eq (i : Fin 2) (w : H Ω) :
    ∀ᵐ z ∂StripMeasure, z ∈ band T →
      p.velocity Ω i w z = p.speed i z • derivative Ω i w (p.P z) := by
  have h : ⇑(p.velocity Ω i w) =ᵐ[StripMeasure] fun z =>
      p.speed i z • p.pull (derivative Ω i w) z :=
    (ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)).coeFn_holder (r := 2) (p.speed i)
      (p.pull (derivative Ω i w))
  filter_upwards [h,p.pull_eq (derivative Ω i w)] with z hz he hz'
  rw [hz,he,indicator_of_mem hz']
  rfl

def sources : H Ω →L[ℝ] Source × Source := readCylinder T (p.values Ω) (p.dx Ω)

/-- Equality of the weak entries to classical derivatives on an open
subregion is sufficient. Nothing is required outside that subregion. -/
theorem physical {L : ℝ} (b : Coordinates (2*L)) (w : H Ω)
    (F : Wave 2) (Z : Set Plane) (d : ℝ × Angle → Plane)
    (hz : ∀ z ∈ band (2*L), b.P z ∈ Z)
    (hs : ∀ i, ∀ᵐ z ∂StripMeasure, z ∈ band (2*L) → b.speed i z = d z i)
    (hp : ∀ z ∈ band (2*L), HasDerivAt (fun x => b.P (x,z.2)) (d z) z.1)
    (hf : ∀ z ∈ Z, DifferentiableAt ℝ F z)
    (hval : ∀ᵐ z, z ∈ Z → restrictValue Ω w z = F z)
    (hgrad : ∀ i, ∀ᵐ z, z ∈ Z → derivative Ω i w z = partialD i F z)
    {U Ux : Function2}
    (hu : ContinuousOn (Function.uncurry U) (closedRegion (2*L)))
    (hux : ContinuousOn (Function.uncurry Ux) (region (2*L)))
    (hu' : ∀ x ∈ Ioo 0 (2*L), ∀ t, HasDerivAt (fun y => U y t) (Ux x t) x)
    (hper : ∀ x ∈ Icc 0 (2*L), Function.Periodic (U x) (2*π))
    (he : ∀ x ∈ Ioo 0 (2*L), ∀ t : ℝ, F (b.P (x,t)) = U x t) :
    ∃ r, RepresentsPath (T := 2*L) (b.sources Ω) w r ∧
      ∀ x ∈ Icc 0 (2*L), ∀ j, r x j = mode U j x := by
  let D := fun z => (d z 0 : ℂ) * partialD 0 F (b.P z) + (d z 1 : ℂ) * partialD 1 F (b.P z)
  have hV : ∀ᵐ z ∂StripMeasure, z ∈ band (2*L) → b.values Ω w z = F (b.P z) := by
    filter_upwards [b.pull_eq (restrictValue Ω w),b.on_plane hval] with z h h' hmem
    change b.pull (restrictValue Ω w) z = _
    rw [h,indicator_of_mem hmem]
    exact h' hmem (hz z hmem)
  have hD : ∀ᵐ z ∂StripMeasure, z ∈ band (2*L) → b.dx Ω w z = D z := by
    filter_upwards [Lp.coeFn_add (b.velocity Ω 0 w) (b.velocity Ω 1 w),
      b.velocity_eq Ω 0 w,b.velocity_eq Ω 1 w,b.on_plane (hgrad 0),b.on_plane (hgrad 1),
      hs 0,hs 1] with z h h₀ h₁ hg₀ hg₁ hs₀ hs₁ hmem
    change (b.velocity Ω 0 w + b.velocity Ω 1 w) z = _
    rw [h,Pi.add_apply,h₀ hmem,h₁ hmem,hg₀ hmem (hz z hmem),hg₁ hmem (hz z hmem),
      hs₀ hmem,hs₁ hmem,Complex.real_smul,Complex.real_smul]
  apply field_path hu hux hu' hper (b.values Ω) (b.dx Ω) w
  · filter_upwards [Measure.ae_ae_of_ae_prod hV] with x h hx
    exact ⟨fun t => F (b.P (x,t)),he x hx,h.mono fun _ h' => h' ⟨hx,trivial⟩⟩
  · filter_upwards [Measure.ae_ae_of_ae_prod hD] with x h hx
    refine ⟨fun t => D (x,t),?_,h.mono fun _ h' => h' ⟨hx,trivial⟩⟩
    intro t
    have hm : (x,(t : Angle)) ∈ band (2*L) := ⟨hx,trivial⟩
    have hder := curve_derivative (hp _ hm) (hf _ (hz _ hm))
    exact hder.unique ((hu' x hx t).congr_of_eventuallyEq (by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact he y hy t))

end Coordinates
#print axioms Rotating.TraceReader.Coordinates.physical
end Rotating.TraceReader
#print axioms Rotating.TraceReader.Coordinates.velocity_eq
