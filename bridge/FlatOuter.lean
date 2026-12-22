import SolvedFamily
import FlatState
noncomputable section
namespace Rotating.Energy.ReturnRings
open MeasureTheory Shell Metric Filter Topology FPW FPW.ModeBanach FPW.StripPacked EndTrace Weak Dilation
open scoped ComplexConjugate RealInnerProductSpace
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

variable (b : ReturnRings) {Ω : Set Plane} {R : ℝ} {m p : Mask}

theorem match_gap (h : b.Setup Ω R m p)
    {a₀ d : ℝ} (ha : b.r.d < a₀) (hd : d < b.e)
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
      ∀ᵐ x ∂volume.restrict (annulus a₀ d), restrictValue Ω u x = b.field m u x := by
  have hsub : annulus a₀ d ⊆ domain R := fun _ hx =>
    mem_ball_zero_iff.mpr ((hx.2.trans_lt hd).trans h.radius)
  have hsep : Disjoint (annulus a₀ d) b.S :=
    Set.disjoint_left.mpr fun _ hx hy => (not_le.mpr ha) (hx.1.trans hy.2)
  have hm' : m.Flat (annulus a₀ d) 1 := fun x hx => h.on_gap x (ha.trans_le hx.1)
  have hp' : Set.EqOn p.a (fun _ => 1) (annulus a₀ d) :=
    fun x hx => h.inside_gap x (lt_of_le_of_lt hx.2 hd)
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
  apply b.exterior_match (compact_annulus _ _) hsub hsep hm' hp' h.toLayout L hL u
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

end Rotating.Energy.ReturnRings
#print axioms Rotating.Energy.ReturnRings.match_gap
