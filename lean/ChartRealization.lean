import UndoWeight
noncomputable section
namespace Rotating.Energy.Meridian
open Set MeasureTheory Filter Topology Shell Weak Metric Mask Solid
open scoped RealInnerProductSpace
open FPW.ModeBanach Orbits
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096
variable {n : ℕ} {R a b : ℝ} {Ω : Set Plane}
theorem chart_realization (hn : 3 ≤ n+2) (r : Annuli) (c f : ContDiffBump (0:Plane))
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
    Realizes hn R g p := by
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
  refine ⟨D,E,0,C,B,U,profiles,above,ne,le,cl,hp.1,?_⟩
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
#print axioms Rotating.Energy.Meridian.chart_realization
