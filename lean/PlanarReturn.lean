import ReturnRings
import MaskTest
noncomputable section
namespace Rotating.Energy.ReturnRings
open MeasureTheory Shell Metric Filter Topology FPW FPW.ModeBanach FPW.StripPacked EndTrace Weak Dilation
open scoped ComplexConjugate RealInnerProductSpace
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

variable (b : ReturnRings) {Ω : Set Plane} {R : ℝ} {m p : Mask}

theorem planar (h : b.Layout Ω R m p)
    (L : H (domain R) ≃L[ℝ] Dual (H (domain R))) (hL : ∀ u, L u = helm (domain R) u)
    {n : ℕ} {W : Type} [TopologicalSpace W] [CompactSpace W]
    (proj : C(Plane,W)) (cut : Bundle) (D : TurnControl → MatrixField)
    (a y : TurnControl → C(W,ℝ)) (β : Coef)
    (c : Coeff b.r.Inner) (x : Space)
    (hD : ∀ i j, AnalyticAt ℝ (fun z => D z i j) (((x,0),0),0))
    (hy : AnalyticAt ℝ y (((x,0),0),0))
    (e : D (((x,0),0),0) = 0)
    (hc : m.interiorBundle cut)
    (hm : ∀ᶠ q in 𝓝 ((x,0),0), m.interiorDeformation (D (q,0))) :
    ∀ l : TurnControl → Bundle, (∀ᶠ z in 𝓝 (((x,0),0),0), Incident.consistent proj cut (((n:ℝ)-2)/2)
      z.2 (D z) (a z) (y z) (l z)) →
      ∀ᶠ q in 𝓝 ((x,0),0), ∀ u v, ((turnEquation Ω n D (fun z => Incident.embed proj (y z)) β (q,0) - (collar Ω b.next (p.adj b.O) (m.coef b.S))) u = weakSource c (inward Ω b.r) v ∨
        (turnEquation Ω n D (fun z => Incident.embed proj (y z)) β (q,0) - (collar Ω b.next (p.adj b.O) (m.coef b.S))) u = turnDatum Ω n D (fun z => Incident.embed proj (y z)) β l (q,0) + weakSource c (inward Ω b.r) v) →
      ∀ z : b.r.Inner, (∫ y, green 2 ‖z.val-y.val‖ * comm (m.coef b.S) (outward Ω b.r) u y ∂area (b.S)) = 0 := by
  intro l hl
  have ht : AnalyticAt ℝ (fun z : TurnControl => z.2) (((x,0),0),0) :=
    (ContinuousLinearMap.snd ℝ ((Space × ℝ) × Point 2) ℝ).analyticAt _
  have hy' : AnalyticAt ℝ (fun z => Incident.embed proj (y z)) (((x,0),0),0) :=
    post (U := C(W,ℝ)) (W := Coef) (Incident.embed proj) hy
  let Y := fun z => Incident.embed proj (y z)
  have ha := pull_integral (space Ω).subtypeL (strength n) β (D := D) hD hy' ht e rfl
  have tq : Tendsto (fun q : (Space × ℝ) × Point 2 => (q,(0:ℝ))) (𝓝 ((x,0),0))
      (𝓝 (((x,0),0),0)) := tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [hm,tq.eventually hl,tq.eventually ha] with q hq hinc hf
  intro u v he
  apply b.zero_return h L hL u
  intro w
  let t := m.cut h.outer w
  have hi (U : Bundle) :
      form (space Ω).subtypeL (principalPart (D (q,0)))
        (volumePart (D (q,0)) (strength n) 0 (Y (q,0)) β) U t =
        (∑ i : Fin 2, ⟪U (some i),t.val (some i)⟫) - ⟪U none,t.val none⟫ :=
    (hf U t).trans (m.plain_test h.outer w _ hq _ _ _ U)
  have hop : turnEquation Ω n D Y β (q,0) u t = helm Ω u t :=
    (hi u.val).trans (helm_apply Ω u t).symm
  have hd : turnDatum Ω n D Y β l (q,0) t = 0 := by
    have hz := m.inside_incident hc hinc
    change -(form (space Ω).subtypeL (principalPart (D (q,0)))
      (volumePart (D (q,0)) (strength n) 0 (Y (q,0)) β) (l (q,0)) t) = 0
    rw [hi]
    simp only [t,m.lifting_zero h.outer w hz,Finset.sum_const_zero,sub_zero,neg_zero]
  have hs : weakSource c (inward Ω b.r) v t = 0 :=
    m.source_zero h.outer (compact_annulus _ _) h.zero w c v
  let C := collar Ω b.next (p.adj b.O) (m.coef b.S)
  have eq : (turnEquation Ω n D Y β (q,0) - C) u t = 0 := by
    rcases he with e1|e2
    · exact (DFunLike.congr_fun e1 t).trans hs
    exact (DFunLike.congr_fun e2 t).trans ((congrArg₂ (· + ·) hd hs).trans (add_zero _))
  exact hop.symm.trans (sub_eq_zero.mp eq)

theorem family (hΩ : Bornology.IsBounded Ω) (h : b.Layout Ω R m p)
    (inv : H (domain R) ≃L[ℝ] Dual (H (domain R))) (hinv : ∀ u, inv u = helm (domain R) u)
    {n : ℕ} (hn : 3 ≤ n) {W : Type} [TopologicalSpace W] [CompactSpace W]
    (proj : C(Plane,W)) (cut : Bundle) (D : TurnControl → MatrixField)
    (a y : TurnControl → C(W,ℝ)) (β : Coef)
    (c : Coeff b.r.Inner) (x : Space)
    (hD : ∀ i j, AnalyticAt ℝ (fun z => D z i j) (((x,0),0),0))
    (ha : AnalyticAt ℝ a (((x,0),0),0)) (hy : AnalyticAt ℝ y (((x,0),0),0))
    (e : D (((x,0),0),0) = 0)
    (hc : m.interiorBundle cut)
    (hm : ∀ᶠ q in 𝓝 ((x,0),0), m.interiorDeformation (D (q,0)))
    (unique : ∀ u, helm Ω u = (collar Ω b.next (p.adj b.O) (m.coef b.S)) u → u = 0)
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
  exact turn_energy Ω hΩ b.r b.next (p.adj b.O) (m.coef b.S) hn proj cut D a y β c
    (m.coef b.S) x hD ha hy e unique
    (b.planar h inv hinv proj cut D a y β c x hD hy e hc hm) hL hj factor T P hg hv adm

end Rotating.Energy.ReturnRings
#print axioms Rotating.Energy.ReturnRings.planar
#print axioms Rotating.Energy.ReturnRings.family
