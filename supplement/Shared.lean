import Match

/-!
# A common finite family and a distinguished pair of walls

The unconditional answer quantifies over two unions. Here the two presentations
use the same family indexed by Fin m, with m chosen before n, k and d.
The predicates below retain the labels from the layout through the exterior
problem, the two zero walls and the change of scale. No part of this file is
needed to prove the original answer.
-/

noncomputable section
namespace Rotating
open Set
variable {n m : ℕ} {A B : Set (Point n)}

/-- H and O are the two central components. The members of P are unchanged. -/
def Shared (m : ℕ) (A B : Set (Point n)) : Prop :=
  ∃ (H O : Set (Point n)) (P : Fin m → Set (Point n)),
    A = H ∪ ⋃ i, P i ∧ B = O ∪ ⋃ i, P i ∧
    component H ∧ component O ∧ closure H ⊆ O ∧
    (∀ i, component (P i)) ∧
    (∀ i, Disjoint (closure O) (closure (P i))) ∧
    Pairwise fun i j => Disjoint (closure (P i)) (closure (P j))

def Labelled (m : ℕ) (k : ℝ) (d : Point n) : Prop :=
  ∃ D E s F, admissible D ∧ admissible E ∧ D.Nonempty ∧ E.Nonempty ∧
    D ⊂ E ∧ closure D ⊂ closure E ∧ Shared m D E ∧ solves k d D s F ∧ solves k d E s F

theorem Shared.pull (L : Point n ≃L[ℝ] Point n) (h : Shared m A B) :
    Shared m (L ⁻¹' A) (L ⁻¹' B) := by
  obtain ⟨H,O,P,rfl,rfl,hH,hO,hsub,hP,hsep,hd⟩ := h
  have cl (V : Set (Point n)) : L ⁻¹' closure V = closure (L ⁻¹' V) :=
    L.toHomeomorph.preimage_closure V
  refine ⟨L ⁻¹' H,L ⁻¹' O,fun i => L ⁻¹' P i,?_,?_,component_pull L hH,component_pull L hO,
    ?_,fun i => component_pull L (hP i),?_,?_⟩
  · rw [preimage_union,preimage_iUnion]
  · rw [preimage_union,preimage_iUnion]
  · rw [← cl];exact preimage_mono hsub
  · intro i;rw [← cl,← cl];exact (hsep i).preimage L
  · intro i j hij;rw [← cl,← cl];exact (hd hij).preimage L

open Submodule
open scoped RealInnerProductSpace InnerProductSpace
variable {k : ℝ} {d a : Point n}

theorem Labelled.pull (hk : 0 < k) (hd : ‖d‖ = 1) (ha : ‖a‖ = 1)
    (h : Labelled m 1 a) : Labelled m k d := by
  let O := (ℝ ∙ (d-a))ᗮ.reflection
  have ho : O d = a := reflection_sub (hd.trans ha.symm)
  let L := changeFrame hk O
  have hc (s : Set (Point n)) : L ⁻¹' closure s = closure (L ⁻¹' s) :=
    L.toHomeomorph.preimage_closure s
  have ne {s : Set (Point n)} (hn : s.Nonempty) : (L ⁻¹' s).Nonempty := by
    obtain ⟨x,hx⟩ := hn
    obtain ⟨y,rfl⟩ := L.surjective x
    exact ⟨y,hx⟩
  obtain ⟨A,B,u,G,hA,hB,hnA,hnB,hab,hab',hs,h1,h2⟩ := h
  exact ⟨L ⁻¹' A,L ⁻¹' B,_,_,admissible_pull L hA,admissible_pull L hB,
    ne hnA,ne hnB,strict_pull L hab,by rw [← hc,← hc];exact strict_pull L hab',
    hs.pull L,solves_pull hk O ho h1,solves_pull hk O ho h2⟩

end Rotating

/-! ## Preserve the two domains when assembling the physical field -/

namespace Rotating.Solid
open Set Topology Filter FPW FPW.ModeBanach FPW.WallProjection Orbits
variable {n m : ℕ} {R L : ℝ} {V W : Set (ℝ × ℝ)}
  {s K : ℕ} {hL : 0 < L} {hs : 1 ≤ s}

theorem labelled_pair (hn : 3 ≤ n+1) {i : Fin n} {C B U : ℝ → ℝ → ℂ}
    {v : Column hL hs K}
    (hv : Profiles V) (hw : Profiles W) (h : Above R W)
    (hne : V.Nonempty) (hle : V ⊂ W) (hcl : closure V ⊂ closure W)
    (labels : Shared m (body n R V) (body n R W))
    (localP : LocalProblem hn i (body n R V) C B U)
    (second : OnSecond R V W C B U v)
    (zero : ∀ θ, middleValue L (s+1) v.packed θ = 0) :
    Labelled m 1 (axialDirection hn) := by
  have hm : 2 ≤ n := by omega
  have h' : Above R V := fun p hp => h p (hcl.1 hp)
  have ne := body_nonempty hm h' hne
  have sub := body_strict hm h hle
  have unit : ‖axialDirection hn‖ = 1 := by simp [axialDirection]
  have phys := (axis_field i (by omega) unit localP.hα localP.hβ localP.ha localP.hb
    localP.sep localP.rim localP.hw localP.away localP.h3 localP.data).2.2
  refine ⟨body n R V,body n R W,_,_,body_admissible hm h' hv,body_admissible hm h hw,
    ne,ne.mono sub.1,sub,closures_strict hm h hcl,labels,phys,phys.restrict sub.1 ?_⟩
  intro x hx
  rw [body_frontier hw.isOpen h,section_iff] at hx
  rcases second _ hx with h1|⟨hc,hb,t,a,he⟩
  · apply phys.2.1
    rwa [body_frontier hv.isOpen h',section_iff]
  · have eq : R + (‖transverse x‖ - R) = ‖transverse x‖ := by ring
    simp only [eq,zero,mul_zero] at hc hb he
    have axis : inner ℝ (axialDirection hn) x = x 0 := by
      change inner ℝ (EuclideanSpace.single (0 : Fin (n+1)) (1:ℝ)) x = x 0
      simp [EuclideanSpace.inner_single_left]
    simp only [total,axis,one_mul,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,revolve,hc,hb,
      sub_add_cancel]
    exact he

def WithLabels (m : ℕ) (hn : 3 ≤ n+1) (R : ℝ) (g : Space) (p : Circle.Chart hL hs K) : Prop :=
  ∃ (V W : Set (ℝ × ℝ)) (i : Fin n) (C B U : ℝ → ℝ → ℂ),
    (Walls L (s+1) g → Shared m (body n R V) (body n R W)) ∧
    (Walls L (s+1) g → Profiles V ∧ Profiles W) ∧ Above R W ∧ V.Nonempty ∧
    V ⊂ W ∧ closure V ⊂ closure W ∧ LocalProblem hn i (body n R V) C B U ∧
    ∀ z ∈ frontier W, z ∈ frontier V ∨
      C z.1 (R+z.2) = 1 ∧ B z.1 (R+z.2) = 1 ∧
      ∃ (t : ℝ) (a : ℂ), Complex.exp (Complex.I * (z.1:ℂ)) + U z.1 (R+z.2) =
        a * p.U L t

set_option maxHeartbeats 1200000 in
theorem labelled_of_charts (r : Shell.Annuli) (hn : 3 ≤ n+1)
    (hr : 3 ≤ s+1) {c : ℝ} (hc : c ≠ 0) (x : Space)
    (small : 2 * traceBound (s+1) * ‖x‖ < 1)
    (v : Circle.Chart hL hs K) (hz : v.column.projected c = 0)
    (hd : (Circle.mean 1 (v.Ux L)).re ≠ 0)
    (q : Space × (ℝ × r.Params) → Inputs L)
    (ha : AnalyticAt ℝ q (x,0,r.base)) (he : q (x,0,r.base) = (v.C,v.low,v.Z))
    (A : Space ≃L[ℝ] Space)
    (hA : HasFDerivAt (fun y => observe hL hs K c (q (y,0,r.base)))
      A.toContinuousLinearMap x)
    (p : ℝ → Space → ℝ → Circle.Chart hL hs K)
    (turn : ∀ᶠ z : ℝ × Space in atTop ×ˢ 𝓝 x,
      ∀ᶠ t in 𝓝 (0:ℝ), let w := p z.1 z.2 t;
        q (rotate t z.2,t,r.physical hn z.1) = (w.C,w.low,w.Z) ∧
        ∀ θ, w.U L θ = (p z.1 z.2 0).U L (θ-t))
    (phys : ∀ᶠ z : ℝ × Space in atTop ×ˢ 𝓝 x, WithLabels m hn z.1 z.2 (p z.1 z.2 0)) :
    Labelled m 1 (axialDirection hn) := by
  let col := fun R g t => (p R g t).column
  obtain ⟨G,hG,h⟩ := finite_walls r hn hr hc x small v.column hz hd q ha he A hA col
    (by
      filter_upwards [turn] with z h
      filter_upwards [h] with t ht
      refine ⟨ht.1,fun j hj => ?_⟩
      exact (Circle.Chart.shift (p := p z.1 z.2 0) (q := p z.1 z.2 t) ht.2 j).trans
        (by rw [show (p z.1 z.2 0).column.u j L = 0 from hj,mul_zero]))
  obtain ⟨R,hR,hp⟩ := (h.and ((tendsto_id.prodMk hG).eventually phys)).exists
  obtain ⟨V,W,i,C,B,U,labels,profiles,above,ne,sub,strict,loc,trace⟩ := hp
  obtain ⟨hv,hw⟩ := profiles hR.2.2.2.2
  refine labelled_pair hn hv hw above ne sub strict (labels hR.2.2.2.2) loc ?_ hR.2.2.1
  intro z hz'
  rcases trace z hz' with h'|⟨hc',hb,t,a,e⟩
  · exact Or.inl h'
  · exact Or.inr ⟨hc',hb,t,a,e.trans (congrArg (a * ·) ((p R (G R) 0).trace t).symm)⟩

end Rotating.Solid

namespace Rotating.Energy.Meridian
open Set MeasureTheory Filter Topology Shell Weak Metric Mask Solid
open scoped RealInnerProductSpace
open FPW.ModeBanach Orbits
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096
variable {n m : ℕ} {R a b : ℝ} {Ω : Set Plane}
theorem labelled_realization (hn : 3 ≤ n+2) (r : Annuli) (c f : ContDiffBump (0:Plane))
    (h0 : r.a = 0) (hc : c.rOut < r.b)
    (hi : f.rIn = r.c) (ho : f.rOut = r.d) (hr : r.d < R)
    (ha : 0 < a) (hac : a < r.c) (hdb : r.d < b)
    (u : H Ω) (w : Wave 2)
    (he : ⇑(restrictValue Ω u) =ᵐ[volume.restrict (annulus a b)] w)
    (v : C(r.Inner,ℂ))
    (hret : ∀ z : r.Inner, v z = ∫ y, propagation (n+2) R ‖z.val-y.val‖
      (z.val 1) (y.val 1) * comm ((up f).coef _) (outward Ω r) u y ∂area (annulus r.c r.d))
    {s K : ℕ} {L : ℝ} {hL : 0 < L} {hs : 1 ≤ s} (g : Space) (p : Circle.Chart hL hs K)
    (D E : Set (ℝ × ℝ)) (V : Set Plane)
    (labels : Walls L (s+1) g → Shared m (body (n+1) R D) (body (n+1) R E))
    (profiles : Walls L (s+1) g → Profiles D ∧ Profiles E)
    (above : Above R E) (ne : D.Nonempty) (le : D ⊂ E) (cl : closure D ⊂ closure E)
    (od : IsOpen D) (op : IsOpen V)
    (sub : annulus a b ⊆ V)
    (loc : ∀ z : ℝ × ℝ, z ∉ closure D → ‖xy z.1 z.2‖ ≤ r.d → xy z.1 z.2 ∈ V)
    (bd : ∀ z : ℝ × ℝ, z ∈ Dᶜ → ‖xy z.1 z.2‖ ≤ r.d →
      ContinuousWithinAt (fun q : ℝ × ℝ => w (xy q.1 q.2)) Dᶜ z)
    (rim : ∀ z ∈ frontier D, ‖xy z.1 z.2‖ ≤ c.rIn ∧
      Incident.incidentValue (exponent n) R⁻¹ z.1 z.2 + w (xy z.1 z.2) = 0)
    (mid : ∀ z ∈ frontier E, z ∈ frontier D ∨ ‖xy z.1 z.2‖ ≤ c.rIn ∧
      ∃ (t : ℝ) (l : ℂ), Incident.incidentValue (exponent n) R⁻¹ z.1 z.2 + w (xy z.1 z.2) = l * p.U L t)
    (reg : ContDiffOn ℝ (↑(⊤:ℕ∞)) w V)
    (field pot : Square)
    (valEq : ⇑field =ᵐ[volume.restrict V] w)
    (potEq : ⇑pot =ᵐ[volume.restrict V] force (n+2) R w)
    (pos : ∀ x ∈ V, 0 < R+x 1)
    (weak : ∀ φ : Smooth, ∀ hφ : tsupport φ ⊆ V,
      ⟪value (Ptest φ),field⟫ + ⟪pot,value φ⟫ =
      weakSource ((down c).adj _) (inward V r) v (ofSmooth φ hφ)) :
    WithLabels m hn R g p := by
  let F := body (n+1) R D
  let U := undo n R w
  let B := lift R (down f)
  let C := lift R (down c)
  let P := fun x : Point (n+2) => (x 0,‖transverse x‖-R)
  have hD : Above R D := fun z hz => above z (cl.1 hz)
  have hcf := hc.trans (r.gap.trans_eq hi.symm)
  have hr' := f.rIn_lt_rOut.trans (ho.trans_lt hr)
  have hR := f.rIn_pos.trans hr'
  have hrim (x : Point (n+2)) (hx : x ∈ frontier F) :
      ‖foot R x‖ ≤ c.rIn ∧ plane (axialDirection hn) x + revolve U x = 0 := by
    rw [show F = body (n+1) R D by rfl,body_frontier od hD,section_iff] at hx
    obtain ⟨hx',ht⟩ := rim _ hx
    refine ⟨hx',?_⟩
    have hh := undo_total n w hR (x 0) (‖transverse x‖-R) (hD _ (frontier_subset_closure hx))
    rw [ht,mul_zero,add_sub_cancel] at hh
    have axis : inner ℝ (axialDirection hn) x = x 0 := by
      change inner ℝ (EuclideanSpace.single (0 : Fin (n+2)) (1:ℝ)) x = x 0
      simp [EuclideanSpace.inner_single_left]
    rw [plane,axis]
    exact hh
  have hbd (x : Point (n+2)) (hx : x ∈ Fᶜ) (hy : ‖foot R x‖ ≤ r.d) :
      ContinuousWithinAt (revolve U) Fᶜ x := by
    have hp : 0 < ‖transverse x‖ := by
      have hh := (abs_le.mp (radius_bound R f (hy.trans_eq ho.symm)).1).1
      linarith
    apply undo_cont hp
    have hm : MapsTo P Fᶜ Dᶜ := fun y h h' => h (section_iff y |>.mpr h')
    have hP : Continuous P := by
      have hh : Continuous (@transverse (n+1)) := (transverseL (n+1)).continuous
      unfold P
      fun_prop
    exact (bd _ (hm hx) hy).comp hP.continuousWithinAt hm
  have hreg (y : Plane) (hy : y ∈ V) := reg.contDiffAt (op.mem_nhds hy)
  have hloc (x : Point (n+2)) (hx : x ∈ (closure F)ᶜ) (hy : ‖foot R x‖ ≤ r.d) :
      foot R x ∈ V ∧ ContDiffAt ℝ 2 (Function.uncurry U) (x 0,‖transverse x‖) := by
    have he : P x ∉ closure D := by
      intro h
      apply hx
      rw [show F = body (n+1) R D by rfl,body_closure hD,section_iff]
      exact h
    have hv := loc (P x) he hy
    have ht := (undo_smooth n (foot R x) (pos _ hv) (hreg _ hv)).of_le
      (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤))
    simp only [foot,left,right,add_sub_cancel] at ht
    exact ⟨hv,ht⟩
  have hsm (x : Plane) (hx : x ∈ annulus r.c r.d) :
      ContDiffAt ℝ 3 (Function.uncurry U) (x 0,R+x 1) := by
    have hv := sub (show x ∈ annulus a b from
      ⟨hac.le.trans hx.1,le_trans hx.2 hdb.le⟩)
    exact (undo_smooth n x (pos _ hv) (hreg _ hv)).of_le
      (WithTop.coe_le_coe.mpr (le_top : (3:ℕ∞) ≤ ⊤))
  have hm : EqOn (slice R (conjugated (n+1) U)) (fun z => amplitude n R * w z) V :=
    fun y hy => undo_slice n w (pos y hy)
  have hp := physical_scatter hn r c f h0 hc hi ho hr ha hac hdb u U w (amplitude n R) hsm
    (fun x hx => hreg x (sub hx)) he (hm.mono sub) v hret (amp_ne n hR) F hrim hbd
    V op hloc hm reg field pot valEq potEq pos weak
  refine ⟨D,E,0,C,B,U,labels,profiles,above,ne,le,cl,hp.1,?_⟩
  intro z hz
  rcases mid z hz with h|⟨hy,t,l,het⟩
  · exact Or.inl h
  have hcut (k : ContDiffBump (0:Plane)) (hk : ‖xy z.1 z.2‖ ≤ k.rIn) :
      lift R (down k) z.1 (R+z.2) = 1 := by
    change (k (xy z.1 (R+z.2-R)) : ℂ) = 1
    rw [add_sub_cancel_left,k.one_of_mem_closedBall (by rwa [mem_closedBall,dist_zero_right]),
      Complex.ofReal_one]
  refine Or.inr ⟨hcut c hy,hcut f (hy.trans (c.rIn_lt_rOut.trans hcf).le),t,
    amplitude n R / amplitude n (R+z.2) * l,?_⟩
  exact (undo_total n w hR z.1 z.2 (above _ (frontier_subset_closure hz))).trans
    (by rw [het,mul_assoc])
end Rotating.Energy.Meridian

namespace Rotating.Energy.Meridian
open Set MeasureTheory Filter Topology Shell Weak Metric Mask Solid
open scoped RealInnerProductSpace
open FPW.ModeBanach Orbits
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096
variable {n m : ℕ} {R a b : ℝ} {Ω : Set Plane}
theorem labels_of_state (hn : 3 ≤ n+2) (r : Annuli) (c f : ContDiffBump (0:Plane))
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
    (labels : Walls L (s+1) g → Shared m (body (n+1) R D) (body (n+1) R E))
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
    WithLabels m hn R g p := by
  let Z := fun q : ℝ × ℝ => xy q.1 q.2
  have hZ : Continuous Z := by unfold Z xy; fun_prop
  have hR := f.rIn_pos.trans (f.rIn_lt_rOut.trans (ho.trans_lt hr))
  have heq (z : ℝ × ℝ) : Incident.incidentValue (exponent n) R⁻¹ z.1 z.2 +
      (w - incoming (exponent n) R⁻¹) (Z z) = w (Z z) := by
    simp [Z,incoming]
  refine labelled_realization hn r c f h0 hc hi ho hr ha hac hdb u
    (w - incoming (exponent n) R⁻¹) he v hret g p D E V labels profiles above ne le cl od op sub loc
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

/-! ## Each passive index identifies the same component at both radii -/

namespace Rotating.Shape
open Set Filter Topology Metric FPW FPW.ModeBanach FPW.CenterParameters
open Energy Energy.Meridian Energy.PlaneTransfer Energy.ProfileCut Solid
open scoped Real
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096

namespace Layout
variable (l : Layout) {r R : ℝ} {u g : Space} {q : Params} {n K : ℕ} {c : ℂ} {w : Wave 2}

theorem split_profile (q : Params) (r : ℝ) :
    l.profile q r = l.piece q r none ∪ ⋃ j, l.piece q b (some j) := by
  rw [l.profile_eq]
  ext z
  simp only [mem_iUnion,mem_union]
  constructor
  · rintro ⟨_|j,h⟩
    · exact Or.inl h
    exact Or.inr ⟨j,h⟩
  rintro (h|⟨j,h⟩)
  · exact ⟨none,h⟩
  exact ⟨some j,h⟩

theorem central_inclusion (q : Params) :
    closure (l.piece q a none) ⊆ l.piece q b none := by
  change closure (axes.toHomeomorph ⁻¹' l.disk q a none) ⊆
    axes.toHomeomorph ⁻¹' l.disk q b none
  rw [← axes.toHomeomorph.preimage_closure]
  apply preimage_mono
  rw [disk,disk,← (place q).image_closure,l.panel_closed ha]
  exact image_mono (closedBall_subset_ball hab)

theorem labelled_components (hn : 2 ≤ n) (hu : Valid (center u))
    (above : Above R (l.profile (center u) b)) (hw : Orbits.Walls L s u) :
    Shared l.N (Solid.body n R (l.profile (center u) a))
      (Solid.body n R (l.profile (center u) b)) := by
  let q := center u
  let T := fun r i => Solid.body n R (l.piece q r i)
  have high (i) : Above R (l.piece q b i) := by
    rw [l.profile_eq] at above
    exact fun p hp => above p (closure_mono (subset_iUnion _ i) hp)
  have inner : Above R (l.piece q a none) :=
    fun p hp => high none p (subset_closure (l.central_inclusion q hp))
  have sep (i j) (hij : i ≠ j) : Disjoint (closure (T b i)) (closure (T b j)) := by
    unfold T
    rw [body_closure (high i),body_closure (high j)]
    exact Disjoint.preimage (split n) (Disjoint.preimage (meridian R)
      (l.profile_sep q hb hbA i j hij))
  have core {r : ℝ} (hr : 0 < r) (w : ℝ → ℂ) (hw' : Orbits.Regular w)
      (he : place q ∘ circleMap 0 r = E ∘ w) : SmoothDisk (l.piece q r none) := by
    apply l.piece_smooth hu hr none 0 _ hw'
    rw [l.border _ hr]
    change range (place q ∘ circleMap 0 r) = _
    rw [he]
    simp only [zero_add,Function.comp_def]
  have ha' := core ha _ (hw 0 (left_mem_Icc.mpr hT.le) a ha) (place_inner hu)
  have hb' := core hb _ (hw L ⟨hL.le,by linarith [hL]⟩ b hb) (place_outer hu)
  refine ⟨T a none,T b none,fun j => T b (some j),?_,?_,
    body_component hn inner ha'.profile,body_component hn (high none) hb'.profile,?_,
    fun j => body_component hn (high (some j)) (l.micro_smooth hu hb j).profile,
    fun j => sep none (some j) (by simp),fun i j hij => sep (some i) (some j)
      (fun he => hij (Option.some.inj he))⟩
  · rw [l.split_profile]
    simp only [T,Solid.body,revolved,preimage_union,preimage_iUnion,q]
  · rw [l.split_profile]
    simp only [T,Solid.body,revolved,preimage_union,preimage_iUnion,q]
  · unfold T
    rw [body_closure inner]
    exact preimage_mono (preimage_mono (l.central_inclusion q))

theorem retains_labels (hg : Good g) (hu : Valid (center u))
    (hn : 3 ≤ n+2) {v : H (l.site hg).Ω} {j : (l.site hg).Inner}
    (h : (l.site hg).Physical n R (center u) v j w)
    (hc : c ≠ 0) (p : Circle.Chart hL (show 1 ≤ 5 by decide) K)
    (hp : ∀ t, p.U L t = c * w ((mainSurface u 0).P L t)) :
    WithLabels l.N hn R u p := by
  let S := l.stage
  have hf : S.radius < R := h.far
  have hd := S.gap.trans S.middle
  obtain ⟨f,d,hf',hd',ht⟩ := h.weak
  obtain ⟨hi,hj⟩ := l.prof_strict (center u)
  have above := l.prof_above (center u)
    (lt_trans (show S.B < S.radius by unfold Stage.radius;linarith) hf)
  refine labels_of_state hn S.rings.r S.c S.f rfl S.inner_end rfl rfl
    (hd.trans (S.high_lt.trans hf)) S.lo_pos S.lo_lt hd v w h.on_ring j h.link u p
    _ _ _ h.state (l.labelled_components (by omega) hu above) (l.both_profiles hu) above
    (l.prof_ne _) hi hj ((l.body_open _ _).preimage axes.continuous)
    ((l.site hg).op _) ((l.site hg).region _) ?_ ?_ (l.middle hu hc p hp)
    h.smooth f d hf' hd' (fun x hx => (l.site hg).side h.far _ x (subset_closure hx)) ht
  · intro z hz hnorm
    rw [← axes_xy] at hnorm ⊢
    exact l.outside hg _ axes.toHomeomorph rfl hz (hnorm.trans_lt (hd.trans S.high_lt))
  intro z hz
  simp_rw [← axes_xy]
  exact l.cover hg hu axes.toHomeomorph rfl z hz

end Layout
end Rotating.Shape


#print axioms Rotating.Shape.Layout.retains_labels
