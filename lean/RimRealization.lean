import RimEnergy
noncomputable section
namespace Rotating.Energy.Meridian
open Set MeasureTheory Filter Topology Shell Weak Metric Mask Solid
open scoped RealInnerProductSpace
open FPW.ModeBanach Orbits
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096
variable {n : ℕ} {R a b : ℝ} {Ω : Set Plane}
theorem realizes_of_state (hn : 3 ≤ n+2) (r : Annuli) (c f : ContDiffBump (0:Plane))
    (h0 : r.a = 0) (hc : c.rOut < r.b)
    (hi : f.rIn = r.c) (ho : f.rOut = r.d) (hr : r.d < R)
    (ha : 0 < a) (hac : a < r.c) (hdb : r.d < b)
    (u : H Ω) (w : Wave 2) {F : Plane ≃ₜ Plane} {δ : Smooth}
    (he : ⇑(restrictValue Ω u) =ᵐ[volume.restrict (annulus a b)] (w - incoming (exponent n) R⁻¹))
    (v : C(r.Inner,ℂ))
    (hret : ∀ z : r.Inner, v z = ∫ y, propagation (n+2) R ‖z.val-y.val‖
      (z.val 1) (y.val 1) * comm ((up f).coef _) (outward Ω r) u y ∂area (annulus r.c r.d))
    {s K : ℕ} {L : ℝ} {hL : 0 < L} {hs : 1 ≤ s} (g : Space) (p : Circle.Chart hL hs K)
    (D E : Set (ℝ × ℝ)) (V : Set Plane)
    (st : State (exponent n) R⁻¹ c.rIn Ω V F δ u w)
    (profiles : Walls L (s+1) g → Profiles D ∧ Profiles E)
    (above : Above R E) (ne : D.Nonempty) (le : D ⊂ E) (cl : closure D ⊂ closure E)
    (od : IsOpen D) (op : IsOpen V)
    (sub : annulus a b ⊆ V)
    (loc : ∀ z : ℝ × ℝ, z ∉ closure D → ‖xy z.1 z.2‖ ≤ r.d → xy z.1 z.2 ∈ V)
    (cover : ∀ z ∈ frontier D, ‖xy z.1 z.2‖ ≤ c.rIn ∧ xy z.1 z.2 ∉ V ∧
      ∃ (J : ℝ) (P : Surface J), Nonempty (Tube P c.rIn Ω V F δ) ∧
        ∀ᶠ y in 𝓝[Dᶜ] z, ∃ x ∈ Icc 0 J, ∃ t, P.P x t = xy y.1 y.2)
    (mid : ∀ z ∈ frontier E, z ∈ frontier D ∨ ‖xy z.1 z.2‖ ≤ c.rIn ∧
      ∃ (t : ℝ) (l : ℂ), w (xy z.1 z.2) = l * p.U L t)
    (reg : ContDiffOn ℝ (↑(⊤:ℕ∞)) (w - incoming (exponent n) R⁻¹) V)
    (field pot : Square)
    (valEq : ⇑field =ᵐ[volume.restrict V] (w - incoming (exponent n) R⁻¹))
    (potEq : ⇑pot =ᵐ[volume.restrict V] force (n+2) R (w - incoming (exponent n) R⁻¹))
    (pos : ∀ x ∈ V, 0 < R+x 1)
    (weak : Interior.Tested r c v V field pot) :
    Realizes hn R g p := by
  let Z := fun q : ℝ × ℝ => xy q.1 q.2
  have hZ : Continuous Z := by unfold Z xy; fun_prop
  have hR := f.rIn_pos.trans (f.rIn_lt_rOut.trans (ho.trans_lt hr))
  have heq (z : ℝ × ℝ) : Incident.incidentValue (exponent n) R⁻¹ z.1 z.2 +
      (w - incoming (exponent n) R⁻¹) (Z z) = w (Z z) := by
    simp [Z,incoming]
  refine chart_realization hn r c f h0 hc hi ho hr ha hac hdb u
    (w - incoming (exponent n) R⁻¹) he v hret g p D E V profiles above ne le cl od op sub loc
    ?_ ?_ ?_ reg field pot valEq potEq pos weak
  · intro z hz hb
    have hcont : ContinuousWithinAt (w ∘ Z) Dᶜ z := by
      by_cases h : z ∈ closure D
      · have hz' : z ∈ frontier D := ⟨h,fun h' => hz (interior_subset h')⟩
        obtain ⟨_,_,J,P,⟨a⟩,hl⟩ := cover z hz'
        let S := Z '' Dᶜ
        have hi : ContinuousWithinAt Z Dᶜ z := hZ.continuousWithinAt
        have hc : ∀ᶠ y in 𝓝[S] (Z z), ∃ x ∈ Icc 0 J, ∃ t, P.P x t = y := by
          have hback : Continuous (fun y : Plane => (y 0,y 1)) := by fun_prop
          have hm : MapsTo (fun y : Plane => (y 0,y 1)) S Dᶜ := by
            rintro _ ⟨q,hq,rfl⟩
            simpa [Z] using hq
          have ht := (hback.continuousWithinAt (s := S) (x := Z z)).tendsto_nhdsWithin hm
          rw [show ((Z z) 0,(Z z) 1) = z by simp [Z]] at ht
          filter_upwards [ht.eventually hl] with y hy
          simpa using hy
        exact (st.boundary a hc).comp hi (mapsTo_image Z _)
      exact (st.smooth _ (loc z h hb)).continuousAt.comp_continuousWithinAt
        (f := Z) hZ.continuousWithinAt
    have hy : 0 < R+Z z 1 := by
      have ht : |Z z 1| ≤ r.d := (PiLp.norm_apply_le (Z z) 1).trans hb
      linarith [(abs_le.mp ht).1]
    have hy' : 0 < 1+R⁻¹*Z z 1 := by
      rw [show 1+R⁻¹*Z z 1 = (R+Z z 1)/R by field_simp]
      exact div_pos hy hR
    exact hcont.sub ((incoming_smooth (exponent n) hy').continuousAt.comp_continuousWithinAt
      (f := Z) hZ.continuousWithinAt)
  · intro z hz
    have h := cover z hz
    exact ⟨h.1,(heq z).trans (st.off _ h.2.1)⟩
  · intro z hz
    rcases mid z hz with h|⟨h,t,l,ht⟩
    · exact Or.inl h
    exact Or.inr ⟨h,t,l,(heq z).trans ht⟩

end Rotating.Energy.Meridian
#print axioms Rotating.Energy.Meridian.realizes_of_state
