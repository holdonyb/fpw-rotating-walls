import LogCollar
noncomputable section
namespace Rotating.Energy.Meridian
open Set Filter Topology FPW Circle MeasureTheory TraceReader
open scoped Real
set_option maxHeartbeats 980000
set_option synthInstance.maxHeartbeats 85000
set_option synthInstance.maxSize 4096
variable {μ τ r L : ℝ} {Ω V : Set Plane} {F : Plane ≃ₜ Plane} {δ : Smooth}
    {u : H Ω} {w : Wave 2} {p : Surface L} {U : Function2}

theorem State.scaled (h : State μ τ r Ω V F δ u w) (a : Tube p r Ω V F δ)
    (c : ℂ) (he : ∀ x ∈ Icc 0 (2*L), ∀ t, U x t = c * p.U w x t) :
    Cylinder L (p.coeff μ τ) U (c • p.Ux w) (c • p.Uxx w) (c • p.Ut w) (c • p.Utt w) := by
  have hc := h.cylinder a
  refine ⟨(continuousOn_const.mul hc.cont).congr
    (fun z hz => he z.1 hz.1 z.2),continuousOn_const.mul hc.cont_x,
    continuousOn_const.mul hc.cont_xx,continuousOn_const.mul hc.cont_t,
    continuousOn_const.mul hc.cont_tt,?_,?_,?_,?_,?_,?_⟩
  · intro x hx t
    apply ((hc.deriv_x x hx t).const_mul c).congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy
    exact he y hy t
  · exact fun x hx t => (hc.deriv_xx x hx t).const_mul c
  · intro x hx t
    rw [funext (he x (Ioo_subset_Icc_self hx))]
    exact (hc.deriv_t x hx t).const_mul c
  · exact fun x hx t => (hc.deriv_tt x hx t).const_mul c
  · intro x hx t
    rw [he _ hx,he _ hx,hc.period x hx t]
  intro x hx t
  simp only [Pi.smul_apply,smul_eq_mul,he _ (Ioo_subset_Icc_self hx)]
  linear_combination c * hc.equation x hx t

theorem State.measured (h : State μ τ r Ω V F δ u w) (a : Tube p r Ω V F δ)
    (c : ℂ) (he : ∀ x ∈ Icc 0 (2*L), ∀ t, U x t = c * p.U w x t)
    (s K : ℕ) (j : ℤ) :
    EqOn (StripPacked.raw s
      (TraceReader.Coordinates.lowRead Ω a.collar.pos a.B c s K u) j)
      (stripLower K (Circle.mode U) j) (Icc 0 (2*L)) := by
  have hc := h.cylinder a
  have hh := TraceReader.Coordinates.field_slices (b := a.B)
    (Z := {x | F x ∈ V ∧ δ x = -1}) (F := w ∘ F) u (U := p.U w) a.into_band
    (h.energy.mono (fun _ h' hx => h' hx.1 hx.2))
    (fun x hx t => congrArg w (a.image x (Ioo_subset_Icc_self hx) t))
  intro x hx
  change StripPacked.raw s (c • finiteModes a.collar.pos s K (a.B.sources Ω) u) j x = _
  rw [StripPacked.raw_smul,TraceReader.Coordinates.low_eq a.collar u
    (hc.cont.mono (Set.prod_mono Ioc_subset_Icc_self Subset.rfl))
    (fun x hx => p.period_U w x (Ioc_subset_Icc_self hx)) hh (h.zero a) s K j hx]
  simp only [stripLower,mode,funext (he x hx),mean_mul]
  split <;> simp

end Rotating.Energy.Meridian
#print axioms Rotating.Energy.Meridian.State.scaled
#print axioms Rotating.Energy.Meridian.State.measured
