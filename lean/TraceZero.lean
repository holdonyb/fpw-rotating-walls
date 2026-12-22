import TraceSolution
noncomputable section
namespace Rotating.TraceReader.Coordinates
open MeasureTheory Energy Filter Set FPW Circle Energy.Mask
open scoped Real ENNReal
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096
variable {Ω : Set Plane} {L : ℝ}

structure Collar (b : Coordinates (2*L)) (Ω : Set Plane) (d : ℝ × Angle → Plane) : Prop where
  pos : 0 < 2*L
  wall : ∀ t : ℝ, b.P (0,t) ∉ Ω
  cont : ContinuousOn (fun z : ℝ × ℝ => b.P (z.1,z.2)) (closedRegion (2*L))
  velocity : ContinuousOn (fun z : ℝ × ℝ => d (z.1,z.2)) (region (2*L))
  speed : ∀ i, ∀ᵐ z ∂StripMeasure, z ∈ band (2*L) → b.speed i z = d z i
  radial : ∀ z ∈ band (2*L), HasDerivAt (fun x => b.P (x,z.2)) (d z) z.1

variable {b : Coordinates (2*L)} {d : ℝ × Angle → Plane}

def initial (hL : 0 < 2*L) (b : Coordinates (2*L)) (Ω : Set Plane) :
    H Ω →L[ℝ] StripEndpoint :=
  (ContinuousMap.evalCLM ℝ (⟨0,le_rfl,hL.le⟩ : Icc (0:ℝ) (2*L))).comp
    ((TraceReader.read hL).comp (b.sources Ω))

theorem initial_eq (hL : 0 < 2*L) {u : H Ω} {r : ℝ → StripEndpoint}
    (hr : RepresentsPath (T := 2*L) (b.sources Ω) u r) :
    initial hL b Ω u = r 0 := by
  obtain ⟨hc,f,g,ef,eg,hf,hg⟩ := hr
  exact read_eq hL _ _ _ f g ef eg hc hf hg ⟨0,le_rfl,hL.le⟩

theorem initial_zero (h : Collar b Ω d) (u : H Ω) : initial h.pos b Ω u = 0 := by
  refine graph_induction (p := fun v => initial h.pos b Ω v = 0)
    (isClosed_eq (initial h.pos b Ω).continuous continuous_const) ?_ u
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
  rw [initial_eq h.pos hr]
  have hz (t : ℝ) : U 0 t = 0 := by
    change f (b.P (0,t)) = 0
    exact image_eq_zero_of_notMem_tsupport (mt (@hf _) (h.wall t))
  ext j
  rw [he 0 ⟨le_rfl,h.pos.le⟩]
  simp [mode,mean,hz]

theorem zero_wall (h : Collar b Ω d) {u : H Ω} {r : ℝ → StripEndpoint}
    (hr : RepresentsPath (T := 2*L) (b.sources Ω) u r) {U : Function2}
    (hc : Continuous (U 0)) (hp : Function.Periodic (U 0) (2*π))
    (he : ∀ j, r 0 j = mode U j 0) : ∀ t, U 0 t = 0 := by
  have h0 : r 0 = 0 := (initial_eq h.pos hr).symm.trans (initial_zero h u)
  have hm (j : ℤ) : (0:ℂ) = mean j (U 0) := by
    rw [h0] at he
    exact he j
  intro t
  have hsum := reconstruct hc hp (c := fun _ => 0) hm (by simp) t
  simpa using hsum.tsum_eq.symm

end Rotating.TraceReader.Coordinates
#print axioms Rotating.TraceReader.Coordinates.initial_zero
#print axioms Rotating.TraceReader.Coordinates.zero_wall
