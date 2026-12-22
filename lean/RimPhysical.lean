import RimState

noncomputable section
namespace Rotating.Energy.Meridian
open Set MeasureTheory Filter Topology Shell Weak Metric Mask Solid Incident Interior Coordinates
open scoped RealInnerProductSpace Real
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096

variable {μ τ r R : ℝ} {Ω V : Set Plane} {F : Plane ≃ₜ Plane} {δ : Smooth}
    {u : H Ω} {l : Bundle} {w : Wave 2} {n : ℕ}

def fill (V : Set Plane) (μ τ : ℝ) (w : Wave 2) : Wave 2 :=
  V.indicator (w + incoming μ τ)

theorem fill_agrees (μ τ : ℝ) (w : Wave 2) :
    EqOn (fill V μ τ w - incoming μ τ) w V := by
  intro x hx
  rw [Pi.sub_apply,fill,indicator_of_mem hx,Pi.add_apply,add_sub_cancel_right]

theorem state_of_raw (hi : ContDiff ℝ 1 F.symm) (hsub : F ⁻¹' V ⊆ Ω)
    (op : IsOpen V) (axis : ∀ x ∈ closure V, 0 < 1+τ*x 1)
    (reg : ContDiffOn ℝ (↑(⊤:ℕ∞)) w V)
    (hl : ⇑(l none) =ᵐ[volume] liftWave F μ τ δ)
    (hu : ⇑((u.val + l : Bundle) none) ∘ F.symm =ᵐ[volume.restrict V] w)
    (he : ∀ x ∈ V, ‖x‖ < r → lap w x + zeroth μ τ (x 1) * w x = 0) :
    State μ τ r Ω V F δ u (fill V μ τ w) := by
  have hd (x) (hx : x ∈ V) : ContDiffAt ℝ 2 w x :=
    (reg.contDiffAt (op.mem_nhds hx)).of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤))
  have hv (x) (hx : x ∈ V) : fill V μ τ w =ᶠ[𝓝 x] w + incoming μ τ := by
    filter_upwards [op.mem_nhds hx] with y hy
    exact indicator_of_mem hy _
  refine ⟨hsub,axis,fun x hx => indicator_of_notMem hx _,?_,?_,?_⟩
  · exact fun x hx => ((hd x hx).add (incoming_smooth μ (axis _ (subset_closure hx)))).congr_of_eventuallyEq
      (hv x hx)
  · intro x hx hb
    have hp := axis x (subset_closure hx)
    rw [nearby_lap (hv x hx),(hv x hx).eq_of_nhds,lap_add_at (hd x hx)
      (incoming_smooth μ hp),Pi.add_apply]
    linear_combination he x hx hb + incoming_eq μ hp
  have ht := TraceReader.Coordinates.total_value u l hi op (mapsTo_preimage F V) hl hu
  filter_upwards [ht] with x h hx hδ
  rw [h hx,fill,indicator_of_mem hx,Pi.add_apply,Pi.sub_apply,Function.comp_apply,liftWave,
    hδ,mul_neg_one,sub_neg_eq_add]
  rfl

theorem physical_state {a : Annuli} {c : ContDiffBump (0:Plane)} {v : C(a.Inner,ℂ)}
    {field pot : Square} (hr : 0 < R) (hi : ContDiff ℝ 1 F.symm) (hsub : F ⁻¹' V ⊆ Ω)
    (op : IsOpen V) (pos : ∀ x ∈ closure V, 0 < R+x 1)
    (reg : ContDiffOn ℝ (↑(⊤:ℕ∞)) w V)
    (hl : ⇑(l none) =ᵐ[volume] liftWave F (exponent n) R⁻¹ δ)
    (hu : ⇑((u.val + l : Bundle) none) ∘ F.symm =ᵐ[volume.restrict V] w)
    (h0 : a.a = 0) (hc : c.rOut < a.b)
    (hf : ⇑field =ᵐ[volume.restrict V] w) (hq : ⇑pot =ᵐ[volume.restrict V] force (n+2) R w)
    (weak : Tested a c v V field pot) :
    State (exponent n) R⁻¹ c.rIn Ω V F δ u (fill V (exponent n) R⁻¹ w) := by
  have hp (x) (hx : x ∈ closure V) : 0 < 1+R⁻¹*x 1 := by
    rw [show 1+R⁻¹*x 1 = (R+x 1)/R by field_simp]
    exact div_pos (pos _ hx) hr
  refine state_of_raw hi hsub op hp reg hl hu ?_
  intro x hx hb
  have h := weak.homogeneous h0 hc op (fun y hy => pos y (subset_closure hy)) reg hf hq hx hb
  rw [zeroth_eq n hr]
  unfold reduced at h
  linear_combination -h

theorem State.covers (h : State μ τ r Ω V F δ u w) {S : Set Plane} {z : Plane}
    (hv : z ∈ V ∨ ∃ (L : ℝ) (p : Surface L), Nonempty (Tube p r Ω V F δ) ∧
      ∀ᶠ y in 𝓝[S] z, ∃ x ∈ Icc 0 L, ∃ t, p.P x t = y) :
    ContinuousWithinAt w S z := by
  rcases hv with hv|⟨L,p,⟨a⟩,ha⟩
  · exact (h.smooth _ hv).continuousAt.continuousWithinAt
  exact h.boundary a ha

end Rotating.Energy.Meridian
#print axioms Rotating.Energy.Meridian.physical_state
#print axioms Rotating.Energy.Meridian.State.covers
