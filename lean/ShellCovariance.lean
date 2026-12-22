import DiskObservation

noncomputable section
namespace Rotating.Shell
open MeasureTheory Filter Topology
variable {E Z X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup X] [NormedSpace ℝ X]

namespace Annuli
variable (r : Annuli) {μ : Measure r.Outer}
  (B : E →L[ℝ] Lp ℂ 1 μ) (J : C(r.Inner,ℂ) →L[ℝ] Z)

def factors : Submodule ℝ (E →L[ℝ] C(r.Inner,ℂ)) where
  carrier := {K | ∀ x, B x = 0 → K x = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro A D ha hd x hx
    rw [add_apply,ha x hx,hd x hx,add_zero]
  smul_mem' := by
    intro c A ha x hx
    rw [smul_apply,ha x hx,smul_zero]

theorem factors_closed : IsClosed (r.factors B : Set (E →L[ℝ] C(r.Inner,ℂ))) := by
  simp only [factors, Set.setOf_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const

theorem respects (K : C(r.Inner × r.Outer,ℂ)) {u v : E} (h : B u = B v) :
    returnMap B K u = returnMap B K v := by
  apply ContinuousMap.ext
  intro z
  rw [return_integral,return_integral,h]

theorem in_factors (K : C(r.Inner × r.Outer,ℂ)) : returnMap B K ∈ r.factors B := by
  intro x hx
  exact (r.respects B K (u := x) (v := 0) (hx.trans (map_zero B).symm)).trans (map_zero _)

theorem reparametrize (A : E →L[ℝ] Z) (K : C(r.Inner × r.Outer,ℂ))
    (b : Z) (u : E × C(r.Inner,ℂ))
    (first : A u.1 - J u.2 = b)
    (second : ∀ z : r.Inner, u.2 z = ∫ t, K (z,t) * B u.1 t ∂μ)
    (inj : Function.Injective (coupled J A (returnMap B K)))
    (w : E) (v : C(r.Inner,ℂ)) (he : A w - J v = b)
    (hv : ∀ z : r.Inner, v z = ∫ t, K (z,t) * B w t ∂μ) :
    u = (w,v) := by
  have e (x : E) (y : C(r.Inner,ℂ))
      (h : ∀ z : r.Inner, y z = ∫ t, K (z,t) * B x t ∂μ) : returnMap B K x + y = 0 := by
    apply ContinuousMap.ext
    intro z
    rw [ContinuousMap.add_apply,return_integral,h,neg_add_cancel]
    rfl
  exact inj (Prod.ext (first.trans he.symm) ((e _ _ second).trans (e _ _ hv).symm))

/-- Both equations at a second chart follow from transport of just
the local weak equation and equality of the measured outer source.
The inner unknown is then forced to be the same, for every kernel. -/
theorem chart_change {K : C(r.Inner × r.Outer,ℂ)}
    {A A' : E →L[ℝ] Z} {b b' : Z} {u u' : E × C(r.Inner,ℂ)}
    (p : A u.1 - J u.2 = b)
    (q : ∀ z : r.Inner, u.2 z = ∫ t, K (z,t) * B u.1 t ∂μ)
    (p' : A' u'.1 - J u'.2 = b')
    (q' : ∀ z : r.Inner, u'.2 z = ∫ t, K (z,t) * B u'.1 t ∂μ)
    (inj : Function.Injective (coupled J A' (returnMap B K)))
    (T : E → E) (S : Z →L[ℝ] Z)
    (lhs : A' (T u.1) = S (A u.1))
    (rhs : S b = b') (fixed : S (J u.2) = J u.2)
    (ring : B (T u.1) = B u.1) :
    u' = (T u.1,u.2) := by
  refine r.reparametrize B J A' K b' u' p' q' inj _ _ ?_ ?_
  · rw [lhs,← fixed,← map_sub,p,rhs]
  · intro z
    rw [ring]
    exact q z

theorem solve_invariant [CompleteSpace E]
    (A : X × ℝ → E →L[ℝ] Z) (b : X × ℝ → Z)
    (x : X) (a : E ≃L[ℝ] Z) (he : A (x,0) = a.toContinuousLinearMap)
    (ha : AnalyticAt ℝ A (x,0)) (hb : AnalyticAt ℝ b (x,0))
    (cancel : ∀ f, returnMap B (flat r.bands) (a.symm (J f)) = 0)
    (init : returnMap B (flat r.bands) (a.symm (b (x,0))) = 0) :
    ∃ (u : X × r.Params → E × C(r.Inner,ℂ)) (U : Set (X × r.Params)),
      U ∈ 𝓝 (x,r.base) ∧ AnalyticAt ℝ u (x,r.base) ∧
      u (x,r.base) = (a.symm (b (x,0)),0) ∧
      (∀ p ∈ U,
        A (p.1,p.2.1) (u p).1 - J (u p).2 = b (p.1,p.2.1) ∧
        ∀ z : r.Inner, (u p).2 z = ∫ t, p.2.2 (z,t) * B (u p).1 t ∂μ) ∧
      (∀ (y y' : X) (k : r.Params), (y,k) ∈ U → (y',k) ∈ U →
        ∀ (T : E → E) (S : Z →L[ℝ] Z),
        (∀ w, A (y',k.1) (T w) = S (A (y,k.1) w)) →
        S (b (y,k.1)) = b (y',k.1) →
        (∀ v, S (J v) = J v) → (∀ w, B (T w) = B w) →
        u (y',k) = (T (u (y,k)).1,(u (y,k)).2)) := by
  obtain ⟨u,hu,h0,h⟩ := r.solve A b J B x a he ha hb cancel init
  let U := {p : X × r.Params |
    A (p.1,p.2.1) (u p).1 - J (u p).2 = b (p.1,p.2.1) ∧
    (∀ z : r.Inner, (u p).2 z = ∫ t, p.2.2 (z,t) * B (u p).1 t ∂μ) ∧
    Function.Bijective (coupled J (A (p.1,p.2.1)) (returnMap B p.2.2))}
  refine ⟨u,U,h,hu,h0,fun p hp => ⟨hp.1,hp.2.1⟩,?_⟩
  intro y y' k hy hy' T S h1 h2 h3 h4
  exact r.chart_change B J (u := u (y,k)) (u' := u (y',k)) hy.1 hy.2.1 hy'.1 hy'.2.1
    hy'.2.2.1 T S (h1 _) h2 (h3 _) (h4 _)

end Annuli
end Rotating.Shell
#print axioms Rotating.Shell.Annuli.reparametrize
#print axioms Rotating.Shell.Annuli.factors_closed
#print axioms Rotating.Shell.Annuli.in_factors
#print axioms Rotating.Shell.Annuli.solve_invariant
