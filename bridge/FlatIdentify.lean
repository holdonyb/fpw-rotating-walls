import FlatOuter
import FlatPaste

noncomputable section
namespace Rotating.Energy.PlaneTransfer
open MeasureTheory Set Filter Topology Metric FPW Shell Meridian
open scoped Real
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096
variable {μ r a b : ℝ} {Ω V : Set Plane} {D : Set ℂ} {F : Plane ≃ₜ Plane}
    {δ : Smooth} {u : H Ω} {w : Wave 2} {s far : Field}

theorem incoming_flat (μ : ℝ) (z : ℂ) : incoming μ 0 (E z) = planeWave 1 1 z := by
  have he : E z 0 = z.re := by change ProfileCut.coords z 0 = _; simp [ProfileCut.coords]
  simp [incoming,Incident.incidentValue,planeWave,he]

theorem trace_flat (st : State μ 0 r Ω V F δ u w)
    (loc : ∀ z ∈ exterior D, ‖z‖ < b → E z ∈ V)
    (cover : ∀ z ∈ frontier D, ∃ (J : ℝ) (P : Surface J), Nonempty (Tube P r Ω V F δ) ∧
      ∀ᶠ y in 𝓝[Dᶜ] z, ∃ x ∈ Icc 0 J, ∃ t, P.P x t = E y)
    (z) (hz : z ∈ Dᶜ) (hb : ‖z‖ < b) : ContinuousWithinAt (w ∘ E) Dᶜ z := by
  by_cases h : z ∈ closure D
  · have hz' : z ∈ frontier D := ⟨h,fun h' => hz (interior_subset h')⟩
    obtain ⟨J,P,⟨A⟩,hl⟩ := cover z hz'
    have ho : MapsTo E.symm (E '' Dᶜ) Dᶜ := by
      rintro _ ⟨q,hq,rfl⟩
      simpa
    have ht := (E.symm.continuous.continuousWithinAt (s := E '' Dᶜ) (x := E z)).tendsto_nhdsWithin ho
    rw [E.symm_apply_apply] at ht
    have hc : ∀ᶠ y in 𝓝[E '' Dᶜ] (E z), ∃ x ∈ Icc 0 J, ∃ t, P.P x t = y := by
      filter_upwards [ht.eventually hl] with y hy
      simpa using hy
    exact (st.boundary A hc).comp E.continuous.continuousWithinAt (mapsTo_image E _)
  exact (st.smooth _ (loc z h hb)).continuousAt.comp_continuousWithinAt E.continuous.continuousWithinAt

/-- Identification of the local planar total field on the whole
observed region, before imposing either of the new wall equations. -/
theorem identify (rings : ReturnRings) (m : Mask)
    (st : State μ 0 r Ω V F δ u w)
    (hD : IsOpen D) (hcon : IsPreconnected (exterior D))
    (ha : 0 < a) (hab : a < b) (hd : rings.r.d < a)
    (hout : ∀ z, a ≤ ‖z‖ → z ∈ exterior D)
    (loc : ∀ z ∈ exterior D, ‖z‖ < b → E z ∈ V)
    (cover : ∀ z ∈ frontier D, E z ∉ V ∧
      ∃ (J : ℝ) (P : Surface J), Nonempty (Tube P r Ω V F δ) ∧
        ∀ᶠ y in 𝓝[Dᶜ] z, ∃ x ∈ Icc 0 J, ∃ t, P.P x t = E y)
    (reg : ContDiffOn ℝ (↑(⊤:ℕ∞)) (w - incoming μ 0) V)
    (he : ∀ x ∈ V, lap (w - incoming μ 0) x + (w - incoming μ 0) x = 0)
    (hgap : ⇑(restrictValue Ω u) =ᵐ[volume.restrict (annulus a b)] (w - incoming μ 0))
    (hext : ⇑(restrictValue Ω u) =ᵐ[volume.restrict (annulus a b)] rings.field m u)
    (sol : Solution 1 1 D s far) :
    ∀ z ∈ Dᶜ, ‖z‖ < b → w (E z) = FPW.total 1 1 s z := by
  obtain ⟨c,hc,hc'⟩ := exists_between hab
  obtain ⟨hreg,hlap,hrad⟩ := rings.exterior_solution u m
  let Q := {x : Plane | a < ‖x‖}
  have hop : IsOpen Q := isOpen_lt continuous_const continuous_norm
  have hsub : Q ⊆ rings.Sᶜ := fun _ hx hy => (not_lt.mpr hy.2) (hd.trans hx)
  have hs : ContDiffOn ℝ 2 (rings.field m u) Q := (hreg 2).mono hsub
  have ho := radiation (c := a) hrad (fun x hx =>
    (hs.contDiffAt (hop.mem_nhds hx)).differentiableAt (by norm_num))
  have hq : Helmholtz 1 (rings.field m u ∘ E) {z | a < ‖z‖} :=
    (pull_eqn hs (fun x hx => hlap x (hsub hx))).mono
      (fun z hz => show a < ‖E z‖ by rwa [norm_E])
  have hr : ContDiffOn ℝ 2 (w - incoming μ 0) V :=
    reg.of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤))
  have hi : Helmholtz 1 (w ∘ E) (exterior D ∩ ball 0 b) := by
    have h1 := (pull_eqn hr he).mono (E := exterior D ∩ ball 0 b)
      (fun z hz => loc z hz.1 (mem_ball_zero_iff.mp hz.2))
    have h2 := (exterior_open D).inter (isOpen_ball (x := (0:ℂ)) (ε := b))
    apply ((planeWave_helmholtz 1 (norm_one : ‖(1:ℂ)‖ = 1) _).add h1 h2).congr h2
    intro z _
    simp [incoming_flat]
  have hw (z) (hz : z ∈ frontier D) : (w ∘ E) z = 0 := st.off _ (cover z hz).1
  apply local_compare (s := rings.field m u ∘ E) hD hcon ha hc hc' hout hi
    (trace_flat st loc (fun z hz => (cover z hz).2)) hw hq ho _ sol
  let Z := {x : Plane | a < ‖x‖ ∧ ‖x‖ < b}
  have hz : IsOpen Z := hop.inter (isOpen_lt continuous_norm continuous_const)
  have hv : Z ⊆ V := by
    intro x hx
    have hx' : ‖E.symm x‖ = ‖x‖ := by rw [← norm_E,E.apply_symm_apply]
    simpa using loc (E.symm x) (hout _ (by rw [hx']; exact hx.1.le)) (by rw [hx']; exact hx.2)
  have ha' : Z ⊆ annulus a b := fun _ hx => ⟨hx.1.le,hx.2.le⟩
  have heq := Measure.eqOn_open_of_ae_eq
    (ae_restrict_of_ae_restrict_of_subset ha' (hgap.symm.trans hext)) hz
    (hr.continuousOn.mono hv) (hs.continuousOn.mono (fun _ hx => hx.1))
  intro z h₁ h₂
  have e := heq (show E z ∈ Z from ⟨by rwa [norm_E],by rwa [norm_E]⟩)
  rw [Pi.sub_apply,incoming_flat] at e
  simp only [Function.comp_apply,FPW.total,← e,add_sub_cancel]

end Rotating.Energy.PlaneTransfer
#print axioms Rotating.Energy.PlaneTransfer.identify
