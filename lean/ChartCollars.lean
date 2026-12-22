import TraceRim
noncomputable section
namespace Rotating.Energy.Coordinates
open Meridian Incident
open Set MeasureTheory Filter Topology Shell Weak Metric Mask Solid
open scoped RealInnerProductSpace
open FPW.ModeBanach Orbits
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096
variable {n : ℕ} {R a b : ℝ} {Ω : Set Plane}
theorem chart_of_collars (hn : 3 ≤ n+2) (rings : ReturnRings) (c f : ContDiffBump (0:Plane))
    (h0 : rings.r.a = 0) (hc : c.rOut < rings.r.b)
    (hi : f.rIn = rings.r.c) (ho : f.rOut = rings.r.d) (hr : rings.r.d < R)
    (ha : 0 < a) (hac : a < rings.r.c) (hdb : rings.r.d < b)
    (u : H Ω) (w : Wave 2)
    (v : C(rings.r.Inner,ℂ))
    (hret : ∀ z : rings.r.Inner, v z = ∫ y, propagation (n+2) R ‖z.val-y.val‖
      (z.val 1) (y.val 1) * comm ((up f).coef _) (outward Ω rings.r) u y ∂area (annulus rings.r.c rings.r.d))
    {s K : ℕ} {L : ℝ} {hL : 0 < L} {hs : 1 ≤ s} (g : Space) (p : Circle.Chart hL hs K)
    (D E : Set (ℝ × ℝ)) (V : Set Plane)
    (profiles : Walls L (s+1) g → Profiles D ∧ Profiles E)
    (above : Above R E) (ne : D.Nonempty) (le : D ⊂ E) (cl : closure D ⊂ closure E)
    (od : IsOpen D) (op : IsOpen V)
    (sub : annulus a b ⊆ V)
    (loc : ∀ z : ℝ × ℝ, z ∉ closure D → ‖xy z.1 z.2‖ ≤ rings.r.d → xy z.1 z.2 ∈ V)
    (bd : ∀ z : ℝ × ℝ, z ∈ Dᶜ → ‖xy z.1 z.2‖ ≤ rings.r.d →
      ContinuousWithinAt (fun q : ℝ × ℝ => w (xy q.1 q.2)) Dᶜ z)
    (mid : ∀ z ∈ frontier E, z ∈ frontier D ∨ ‖xy z.1 z.2‖ ≤ c.rIn ∧
      ∃ (t : ℝ) (l : ℂ), Incident.incidentValue (exponent n) R⁻¹ z.1 z.2 + w (xy z.1 z.2) = l * p.U L t)
    (cont : ContinuousOn w V)
    (pos : ∀ x ∈ closure V, 0 < R+x 1)
    (M : TurnControl → MatrixField) (β : Coef)
    (l : TurnControl → Bundle) (z : TurnControl)
    (k p' : Mask) (hk : k.Flat rings.O 0)
    {W : Type} [TopologicalSpace W] [CompactSpace W]
    (proj : C(Plane,W)) (A y : TurnControl → C(W,ℝ)) (δ : Smooth)
    (hc₁ : HasCompactSupport ⇑δ)
    (hc₂ : EqOn (⇑δ) 0 (annulus a b))
    (hl : consistent proj (graph δ) (((↑(n+2:ℕ):ℝ)-2)/2)
      z.2 (M z) (A z) (y z) (l z))
    (F : Plane ≃ₜ Plane) (hF : ContDiff ℝ 1 F) (hiF : ContDiff ℝ 1 F.symm)
    (hΩ : IsOpen Ω) (hV : Bornology.IsBounded V) (hsub : F ⁻¹' V ⊆ Ω)
    (hmask : ∀ x, F x ∈ V → k.a x = 1)
    (inner : EqOn F id (annulus c.rIn c.rOut)) (outer : EqOn F id (annulus a b))
    (hM : Aligned F (M z)) (hz : z.2 = R⁻¹)
    (hg : Regular (M z) (embed proj (y z)) z.2)
    (hcut : ∀ x ∈ tsupport ⇑δ, A z (proj x) = F x 0 ∧ y z (proj x) = F x 1)
    (hy : ∀ x, F x ∈ V → y z (proj x) = F x 1)
    (hβ : ∀ᵐ x, F x ∈ V → β x = 1)
    (hu : ⇑((u.val + l z : Bundle) none) ∘ F.symm =ᵐ[volume.restrict V] w)
    (cover : ∀ q ∈ frontier D, ‖xy q.1 q.2‖ ≤ c.rIn ∧
      ∃ (J : ℝ) (B : TraceReader.Coordinates (2*J)) (d : ℝ × TraceReader.Angle → Plane),
        TraceReader.Coordinates.Collar B Ω d ∧
        (∀ z ∈ TraceReader.band (2*J), F (B.P z) ∈ V) ∧
        (∀ t : ℝ, δ (B.P (0,t)) = -1) ∧
        (∀ z ∈ Circle.closedRegion (2*J), let X := F (B.P (z.1,z.2));
          (X 0,X 1) ∈ Dᶜ ∧ ‖X‖ ≤ rings.r.d) ∧
        ∃ t : ℝ, F (B.P (0,t)) = xy q.1 q.2)
    (eq : turnEquation Ω (n+2) M (fun q => embed proj (y q)) β z u -
      collar Ω rings.next (p'.adj rings.O) ((up f).coef rings.S) u -
      weakSource ((down c).adj _) (inward Ω rings.r) v = turnDatum Ω (n+2) M (fun q => embed proj (y q)) β l z) :
    Realizes hn R g p := by
  obtain ⟨w',field,pot,hreg,hraw,he,hf,hq,weak⟩ := interior_from_energy hn rings c f h0 hc hi ho
    hr ha hac hdb u v hret V op sub pos M β l z k p' hk proj A y δ hc₁ hc₂ hl F hF hiF hΩ
    hV hsub hmask inner outer hM hz hg hcut hy hβ eq
  have hs' := hraw.symm.trans hu
  have hpt : EqOn w' w V := Measure.eqOn_open_of_ae_eq hs' op hreg.continuousOn cont
  have reg : ContDiffOn ℝ (↑(⊤:ℕ∞)) w V := hreg.congr hpt.symm
  have he' : ⇑(restrictValue Ω u) =ᵐ[volume.restrict (annulus a b)] w :=
    he.trans (ae_restrict_of_ae_restrict_of_subset sub hs')
  have hq' : ⇑pot =ᵐ[volume.restrict V] force (n+2) R w := by
    filter_upwards [hq,hs'] with x hx hx'
    rw [hx,force,force,hx']
  have rim (q) (hq : q ∈ frontier D) : ‖xy q.1 q.2‖ ≤ c.rIn ∧
      incidentValue (exponent n) R⁻¹ q.1 q.2 + w (xy q.1 q.2) = 0 := by
    obtain ⟨hle,J,B,d,col,into,cut,closed,t,atq⟩ := cover q hq
    refine ⟨hle,?_⟩
    let X := fun z : ℝ × ℝ => F (B.P (z.1,z.2))
    have hX : ContinuousOn X (Circle.closedRegion (2*J)) :=
      F.continuous.comp_continuousOn col.cont
    have hcl : ContinuousOn (fun z => w (X z)) (Circle.closedRegion (2*J)) := by
      let P := fun z => (X z 0,X z 1)
      have hP : ContinuousOn P (Circle.closedRegion (2*J)) :=
        ((EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ).continuous.comp_continuousOn hX).prodMk
          ((EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ).continuous.comp_continuousOn hX)
      intro z hz'
      have hc' := bd (P z) (closed z hz').1 (by
        change ‖xy (X z 0) (X z 1)‖ ≤ _
        rw [both]
        exact (closed z hz').2)
      simpa only [Function.comp_def,P,both] using hc'.comp (hP z hz')
        (show MapsTo P (Circle.closedRegion (2*J)) Dᶜ from fun y hy' => (closed y hy').1)
    have H := TraceReader.Coordinates.sound_soft B u hF hiF hM hc₁ hcut hl op
      (op.preimage F.continuous) (mapsTo_preimage F V) reg hu d col into cut hcl t
    have hn' : (((↑(n+2:ℕ):ℝ)-2)/2) = exponent n := by
      unfold exponent
      push_cast
      ring
    simpa only [atq,left,right,hz,hn'] using H
  exact chart_realization hn rings.r c f h0 hc hi ho hr ha hac hdb u w he' v hret g p
    D E V profiles above ne le cl od op sub loc bd rim mid reg field pot (hf.trans hs') hq'
    (fun x hx => pos x (subset_closure hx)) weak

end Rotating.Energy.Coordinates
#print axioms Rotating.Energy.Coordinates.chart_of_collars
