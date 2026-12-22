import RimSurface
import RimDescent

noncomputable section
namespace Rotating.Energy.Meridian
open Set Filter Topology FPW Circle MeasureTheory TraceReader
open scoped Real
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096

/-- A physical total field. Values outside V are set to zero.
Only interior regularity and agreement almost everywhere near the walls
are required to obtain boundary continuity. -/
structure State (μ τ r : ℝ) (Ω V : Set Plane) (F : Plane ≃ₜ Plane)
    (δ : Smooth) (u : H Ω) (w : Wave 2) : Prop where
  domain : F ⁻¹' V ⊆ Ω
  axis : ∀ x ∈ closure V, 0 < 1+τ*x 1
  off : ∀ x ∉ V, w x = 0
  smooth : ∀ x ∈ V, ContDiffAt ℝ 2 w x
  equation : ∀ x ∈ V, ‖x‖ < r → lap w x + zeroth μ τ (x 1) * w x = 0
  energy : ∀ᵐ x, F x ∈ V → δ x = -1 → restrictValue Ω u x = w (F x)

structure Tube {L : ℝ} (p : Surface L) (r : ℝ) (Ω V : Set Plane)
    (F : Plane ≃ₜ Plane) (δ : Smooth) where
  B : TraceReader.Coordinates (2*L)
  d : ℝ × Angle → Plane
  collar : TraceReader.Coordinates.Collar B Ω d
  image : ∀ x ∈ Icc 0 (2*L), ∀ t : ℝ, F (B.P (x,t)) = p.P x t
  into : ∀ x ∈ Ioc 0 (2*L), ∀ t, p.P x t ∈ V
  near : ∀ x ∈ Ioo 0 (2*L), ∀ t, ‖p.P x t‖ < r
  cut : ∀ x ∈ Ioo 0 (2*L), ∀ t : ℝ, δ (B.P (x,t)) = -1

variable {μ τ r L : ℝ} {Ω V : Set Plane} {F : Plane ≃ₜ Plane} {δ : Smooth}
    {u : H Ω} {w : Wave 2} {p : Surface L}
local instance : Fact (0 < (2:ℝ)*π) := ⟨by positivity⟩

theorem Tube.pos (a : Tube p r Ω V F δ) : 0 < L := by linarith [a.collar.pos]

theorem Tube.into_band (a : Tube p r Ω V F δ) :
    ∀ z ∈ band (2*L), F (a.B.P z) ∈ V ∧ δ (a.B.P z) = -1 := by
  rintro ⟨x,t⟩ ⟨hx,_⟩
  let s := AddCircle.equivIoc (2*π) 0 t
  have ht : (s.val : Angle) = t := AddCircle.coe_equivIoc
  rw [← ht,a.image x (Ioo_subset_Icc_self hx) s.val]
  exact ⟨a.into x (Ioo_subset_Ioc_self hx) s.val,a.cut x hx s.val⟩

theorem Tube.in_closure (a : Tube p r Ω V F δ) (x) (hx : x ∈ Icc 0 (2*L)) (t) :
    p.P x t ∈ closure V := by
  have hc : ContinuousOn (fun y => p.P y t) (Icc 0 (2*L)) :=
    p.cont.comp (f := fun y => (y,t)) (by fun_prop) (fun _ h => ⟨h,trivial⟩)
  have hc' : ContinuousOn (fun y => p.P y t) (closure (Ioc 0 (2*L))) := by
    rwa [closure_Ioc a.collar.pos.ne]
  have hi : x ∈ closure (Ioc 0 (2*L)) := by rwa [closure_Ioc a.collar.pos.ne]
  exact MapsTo.closure_of_continuousOn
    (show MapsTo (fun y => p.P y t) (Ioc 0 (2*L)) V from fun y h => a.into y h t) hc' hi

theorem State.zero (h : State μ τ r Ω V F δ u w) (a : Tube p r Ω V F δ) :
    ∀ t, p.U w 0 t = 0 := by
  intro t
  rw [Surface.U,← a.image 0 (left_mem_Icc.mpr a.collar.pos.le)]
  exact h.off _ (fun h' => a.collar.wall t (h.domain h'))

theorem State.openCylinder (h : State μ τ r Ω V F δ u w) (a : Tube p r Ω V F δ) :
    OpenCylinder L (p.coeff μ τ) (p.U w) (p.Ux w) (p.Uxx w) (p.Ut w) (p.Utt w) :=
  p.openCylinder w μ τ (fun x hx t => h.smooth _ (a.into x (Ioo_subset_Ioc_self hx) t))
    (fun x hx t => h.equation _ (a.into x (Ioo_subset_Ioc_self hx) t) (a.near x hx t))

theorem State.coeff_cont (h : State μ τ r Ω V F δ u w) (a : Tube p r Ω V F δ) :
    ContinuousOn (Function.uncurry (p.coeff μ τ)) (closedRegion (2*L)) :=
  p.coeff_cont μ τ (fun x hx t => h.axis _ (a.in_closure x hx t))

theorem State.edge (h : State μ τ r Ω V F δ u w) (a : Tube p r Ω V F δ) :
    ContinuousOn (Function.uncurry (p.U w)) (closedRegion L) := by
  let Z := {x | F x ∈ V ∧ δ x = -1}
  have hv : ∀ᵐ x, x ∈ Z → restrictValue Ω u x = (w ∘ F) x :=
    h.energy.mono fun _ hx h' => hx h'.1 h'.2
  apply TraceReader.Coordinates.continuous_edge a.collar (h.openCylinder a)
    (h.coeff_cont a) (fun x hx => p.coeff_period μ τ x (Ioo_subset_Icc_self hx)) u
    a.into_band hv _ (h.zero a)
  intro x hx t
  exact congrArg w (a.image x (Ioo_subset_Icc_self hx) t)

theorem State.cylinder (h : State μ τ r Ω V F δ u w) (a : Tube p r Ω V F δ) :
    Cylinder L (p.coeff μ τ) (p.U w) (p.Ux w) (p.Uxx w) (p.Ut w) (p.Utt w) := by
  have o := h.openCylinder a
  refine ⟨?_,o.cont_x,o.cont_xx,o.cont_t,o.cont_tt,o.deriv_x,o.deriv_xx,o.deriv_t,
    o.deriv_tt,p.period_U w,o.equation⟩
  intro z hz
  rcases hz.1.1.eq_or_lt with hz'|hz'
  · have hl : z ∈ closedRegion L := ⟨⟨hz.1.1,hz' ▸ a.pos.le⟩,trivial⟩
    apply (h.edge a z hl).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (continuous_fst.continuousAt.preimage_mem_nhds (gt_mem_nhds (hz' ▸ a.pos)))]
      with y hy hy'
    exact ⟨⟨hy.1.1,le_of_lt hy'⟩,trivial⟩
  · exact (h.smooth _ (a.into z.1 ⟨hz',hz.1.2⟩ z.2)).continuousAt.comp_continuousWithinAt
      (f := Function.uncurry p.P) (p.cont z hz)

theorem State.boundary (h : State μ τ r Ω V F δ u w) (a : Tube p r Ω V F δ)
    {S : Set Plane} {z : Plane}
    (hv : ∀ᶠ y in 𝓝[S] z, ∃ x ∈ Icc 0 L, ∃ t, p.P x t = y) :
    ContinuousWithinAt w S z :=
  descend (p.cont.mono (Set.prod_mono (Icc_subset_Icc_right (by linarith [a.pos]))
    (Subset.refl _))) (fun x hx => p.period x ⟨hx.1,by linarith [hx.2,a.pos]⟩)
      (h.edge a) hv

end Rotating.Energy.Meridian
#print axioms Rotating.Energy.Meridian.State.cylinder
#print axioms Rotating.Energy.Meridian.State.boundary
