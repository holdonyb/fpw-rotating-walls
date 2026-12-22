import MoveSquare
noncomputable section
namespace Rotating.Energy.Coordinates
open Set Filter Topology Metric MeasureTheory Shell Weak Mask
open scoped RealInnerProductSpace ENNReal
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 65000
set_option synthInstance.maxSize 4096

namespace ProperMove
variable {F : Plane ≃ₜ Plane} (h : ProperMove F) {Ω V : Set Plane}

theorem smooth_grad (f : Smooth) (j : Fin 2) :
    ⇑(h.bundle (graph f) (some j)) =ᵐ[volume] partialD j (⇑f ∘ F) := by
  filter_upwards [h.slope (graph f) j,pull_ae h.back (value_ae (diff 0 f)),
    pull_ae h.back (value_ae (diff 1 f))] with x hx h₀ h₁
  refine hx.trans ?_
  change mat F x 0 j • value (diff 0 f) (F x) + mat F x 1 j • value (diff 1 f) (F x) = _
  rw [h₀,h₁,diff_apply,diff_apply]
  exact (chain (h.forward.differentiable one_ne_zero x)
    ((f.smooth 1).differentiable one_ne_zero (F x)) j).symm

theorem smooth_value (f : Smooth) :
    ⇑(h.bundle (graph f) none) =ᵐ[volume] (⇑f ∘ F) :=
  (h.read_eq (value f)).trans (pull_ae h.back (value_ae f))

theorem transport_mem (ho : IsOpen Ω) (hb : Bornology.IsBounded V)
    (hs : F ⁻¹' V ⊆ Ω) (u : H V) : h.bundle u.val ∈ space Ω := by
  refine graph_induction (p := fun w : H V => h.bundle w.val ∈ space Ω)
    ((denseGraph Ω).isClosed_topologicalClosure.preimage
      (h.bundle.continuous.comp (space V).subtypeL.continuous)) ?_ u
  intro f hf
  have hc : HasCompactSupport ⇑f :=
    hb.isCompact_closure.of_isClosed_subset (isClosed_tsupport _) (hf.trans subset_closure)
  obtain ⟨t,ht,hd⟩ := Approx.compact_graph ho ((f.smooth 1).comp h.forward)
    (hc.comp_homeomorph F) (by rw [tsupport_comp_eq_preimage]; exact (preimage_mono hf).trans hs)
  have eq : h.bundle (graph f) = t.val := by
    apply PiLp.ext
    rintro (_|i)
    · exact Lp.ext ((h.smooth_value f).trans ht.symm)
    exact Lp.ext ((h.smooth_grad f i).trans (hd i).symm)
  change h.bundle (graph f) ∈ space Ω
  rw [eq]
  exact t.property

def transport (ho : IsOpen Ω) (hb : Bornology.IsBounded V)
    (hs : F ⁻¹' V ⊆ Ω) : H V →L[ℝ] H Ω :=
  (h.bundle.comp (space V).subtypeL).codRestrict (space Ω) (h.transport_mem ho hb hs)

theorem transport_value (ho : IsOpen Ω) (hb : Bornology.IsBounded V)
    (hs : F ⁻¹' V ⊆ Ω) (u : H V) :
    ⇑(restrictValue Ω (h.transport ho hb hs u)) =ᵐ[volume] (⇑(restrictValue V u) ∘ F) :=
  h.read_eq (restrictValue V u)

theorem onto (ho : IsOpen Ω) (hb : Bornology.IsBounded V) (hs : F ⁻¹' V ⊆ Ω)
    (hop : IsOpen V) (hbo : Bornology.IsBounded Ω) (hi : F.symm ⁻¹' Ω ⊆ V) :
    Function.Surjective (h.transport ho hb hs) := by
  intro u
  let t := h.inv.transport hop hbo hi u
  refine ⟨t,value_injective Ω (Lp.ext ?_)⟩
  filter_upwards [h.transport_value ho hb hs t,pull_ae h.back
    (h.inv.transport_value hop hbo hi u)] with x hx hx'
  rw [hx,Function.comp_apply]
  change restrictValue V t (F x) = restrictValue Ω u (F.symm (F x)) at hx'
  rwa [F.symm_apply_apply] at hx'

end ProperMove
end Rotating.Energy.Coordinates
#print axioms Rotating.Energy.Coordinates.ProperMove.transport_value
#print axioms Rotating.Energy.Coordinates.ProperMove.onto
