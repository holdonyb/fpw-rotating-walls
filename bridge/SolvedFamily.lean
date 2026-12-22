import WeakUnique
import Complement
import Revolution
noncomputable section
namespace Rotating.Energy.ReturnRings
open Set MeasureTheory Shell Metric Filter Topology FPW FPW.ModeBanach FPW.StripPacked EndTrace Weak Dilation Mask
open scoped ComplexConjugate RealInnerProductSpace
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 4096
variable (b : ReturnRings) {Ω : Set Plane} {m p : Mask}

def Configured (Ω : Set Plane) (m p : Mask) : Prop :=
  IsOpen Ω ∧ IsPreconnected Ω ∧ ∃ R, b.Setup Ω R m p ∧
    ∃ L : H (domain R) ≃L[ℝ] Dual (H (domain R)), ∀ u, L u = helm (domain R) u

theorem install {ι : Type} [Finite ι] {A : ℝ} (h : 0 < A) (D : ι → Set Plane)
    (disk : ∀ i, ∃ e : Plane ≃ₜ Plane, D i = e ⁻¹' ball 0 1)
    (sep : ∀ i j, i ≠ j → Disjoint (closure (D i)) (closure (D j)))
    (sub : closure (⋃ i, D i) ⊆ closedBall 0 A) :
    ∃ R > A+6, (around A h).Configured (domain R \ closure (⋃ i, D i))
      (up (second A h)) (down (lastCut A h)) := by
  classical
  obtain ⟨R,hr,inv,_⟩ := perforated A h
  refine ⟨R,hr,isOpen_ball.sdiff isClosed_closure,?_,R,setup_disk h _ sub hr,inv⟩
  let B := fun i => closure (D i)
  have hi (i : ι) : B i ⊆ domain R :=
    (closure_mono (subset_iUnion D i)).trans (sub.trans (closedBall_subset_ball (by linarith)))
  have aux : ∀ s : Set ι, s.Finite → IsConnected (domain R \ ⋃ i ∈ s, B i) := by
    intro s hs
    induction s, hs using Set.Finite.induction_on with
    | empty =>
      simpa using (convex_ball (0:Plane) R).isConnected
        (nonempty_ball.mpr (by linarith : 0 < R))
    | @insert i s _ hs ih =>
      obtain ⟨e,he⟩ := disk i
      have hB : B i = e ⁻¹' closedBall 0 1 := by
        unfold B
        rw [he,← e.preimage_closure,closure_ball _ one_ne_zero]
      have hc : IsClosed (⋃ j ∈ s, B j) := hs.isClosed_biUnion (fun _ _ => isClosed_closure)
      have hm : B i ⊆ domain R \ ⋃ j ∈ s, B j := by
        intro x hx
        refine ⟨hi i hx,?_⟩
        intro hx'
        obtain ⟨j,hj⟩ := mem_iUnion.mp hx'
        obtain ⟨hj,hxj⟩ := mem_iUnion.mp hj
        exact disjoint_left.mp (sep i j (by rintro rfl; contradiction)) hx hxj
      rw [biUnion_insert,union_comm,← sdiff_sdiff,hB]
      exact Solid.remove_disk (Solid.dim (by decide : 2 ≤ 2)) e ih (isOpen_ball.sdiff hc) (hB ▸ hm)
  rw [closure_iUnion_of_finite]
  simpa [B] using (aux univ (Set.finite_univ)).isPreconnected

theorem solved_family (h : b.Configured Ω m p)
    {n : ℕ} (hn : 3 ≤ n) {W : Type} [TopologicalSpace W] [CompactSpace W]
    (proj : C(Plane,W)) (cut : Bundle) (D : TurnControl → MatrixField)
    (a y : TurnControl → C(W,ℝ)) (β : Coef)
    (c : Coeff b.r.Inner) (x : Space)
    (hD : ∀ i j, AnalyticAt ℝ (fun z => D z i j) (((x,0),0),0))
    (ha : AnalyticAt ℝ a (((x,0),0),0)) (hy : AnalyticAt ℝ y (((x,0),0),0))
    (e : D (((x,0),0),0) = 0)
    (hc : m.interiorBundle cut)
    (hm : ∀ᶠ q in 𝓝 ((x,0),0), m.interiorDeformation (D (q,0)))
    {j K : ℕ} {L : ℝ} (hL : 0 < L) (hj : 1 ≤ j) (factor : ℝ)
    (T : (H Ω) →L[ℝ] StripEndpoint) (P : (H Ω) →L[ℝ] StripPacked (2*L))
    {g : Space × b.r.Turn → Frame} {v : Space × b.r.Turn → StripPacked (2*L)}
    (hg : ∀ q, q < j+1 → ∀ i, AnalyticAt ℝ (fun p => g p q i) (x,0,b.r.base))
    (hv : AnalyticAt ℝ v (x,0,b.r.base))
    (adm : Admissible (by linarith : 0 < 2*L) hj K (v (x,0,b.r.base))) :
    ∃ l : TurnControl → Bundle, AnalyticAt ℝ l (((x,0),0),0) ∧
      (∀ᶠ z in 𝓝 (((x,0),0),0), Incident.consistent proj cut (((n:ℝ)-2)/2)
      z.2 (D z) (a z) (y z) (l z)) ∧
    ∃ u : ((Space × ℝ) × Point 2) × b.r.Params → (H Ω) × C(b.r.Inner,ℂ),
      AnalyticAt ℝ u (((x,0),0),b.r.base) ∧
      (∀ᶠ q in 𝓝 ((x,0),0), (u (q,b.r.base)).2 = 0 ∧ (turnEquation Ω n D (fun z => Incident.embed proj (y z)) β (q,0) - (collar Ω b.next (p.adj b.O) (m.coef b.S))) (u (q,b.r.base)).1 = turnDatum Ω n D (fun z => Incident.embed proj (y z)) β l (q,0)) ∧
      (∀ᶠ z : ℝ × ((Space × ℝ) × Point 2) in atTop ×ˢ 𝓝 ((x,0),0),
        let cfg := (z.2,b.r.physical hn z.1)
        turnEquation Ω n D (fun z => Incident.embed proj (y z)) β (z.2,z.1⁻¹) (u cfg).1 - (collar Ω b.next (p.adj b.O) (m.coef b.S)) (u cfg).1 - weakSource c (inward Ω b.r) (u cfg).2 = turnDatum Ω n D (fun z => Incident.embed proj (y z)) β l (z.2,z.1⁻¹) ∧
        ∀ w : b.r.Inner, (u cfg).2 w = ∫ y, propagation n z.1 ‖w.val-y.val‖
          (w.val 1) (y.val 1) * comm (m.coef b.S) (outward Ω b.r) (u cfg).1 y ∂area (annulus b.r.c b.r.d)) ∧
      let field := fun p => (u p).1
      let low := fun p : Space × b.r.Turn => P (field (((p.1,p.2.1),0),p.2.2))
      let q := EndTrace.data (L := L) (j+1) T (field ∘ b.r.turnShift) g v low
      let F := Rotating.observe hL hj K factor ∘ q
      AnalyticAt ℝ q (x,0,b.r.base) ∧ AnalyticAt ℝ F (x,0,b.r.base) ∧
      ∃ δ C : ℝ, 0 < δ ∧ ∀ᶠ R : ℝ in atTop, ∀ y ∈ ball x δ,
        dist (jet F (y,0,b.r.physical hn R)) (jet F (y,0,b.r.base)) ≤ C / Real.sqrt R := by
  obtain ⟨hop,hcon,R,hs,L',hL'⟩ := h
  exact b.family (isBounded_ball.subset hs.subset) hs.toLayout L' hL'
    hn proj cut D a y β c x hD ha hy e hc hm
    (b.unique hop hcon hs L' hL') hL hj factor T P hg hv adm

end Rotating.Energy.ReturnRings
#print axioms Rotating.Energy.ReturnRings.install
#print axioms Rotating.Energy.ReturnRings.solved_family
