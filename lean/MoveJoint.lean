import MoveCoupling
noncomputable section
namespace Rotating.Weak
open MeasureTheory Shell Metric Filter Topology

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]


/-- Pointwise uniqueness, so subsequent chart comparisons use only the two equations. -/
theorem chart_solution (r : Annuli) {μ : Measure r.Inner} {ν : Measure r.Outer}
    (a : X × ℝ → V →L[ℝ] Dual V) (b : X × ℝ → Dual V)
    (m D : V →L[ℝ] Dual V)
    (c : Coeff r.Inner) (χ : Coeff r.Outer) (t : LocalData V μ) (s : LocalData V ν)
    (x : X) (ha : AnalyticAt ℝ a (x,0)) (hb : AnalyticAt ℝ b (x,0))
    (hm : IsCompactOperator m) (hD : IsCompactOperator D)
    (hc : IsCoercive (a (x,0) + m))
    (unique : ∀ u, a (x,0) u = D u → u = 0)
    (planar : ∀ᶠ q in 𝓝 x, ∀ u v, ((a (q,0) - D) u = weakSource c t v ∨
        (a (q,0) - D) u = b (q,0) + weakSource c t v) →
      ∀ z : r.Inner, (∫ y, green 2 ‖z.val-y.val‖ * comm χ s u y ∂ν) = 0)
    :
    ∃ u : X × r.Params → V × C(r.Inner,ℂ),
      AnalyticAt ℝ u (x,r.base) ∧
      (∀ᶠ q in 𝓝 x, (u (q,r.base)).2 = 0 ∧ (a (q,0) - D) (u (q,r.base)).1 = b (q,0)) ∧
      ∀ᶠ p in 𝓝 (x,r.base),
        (a (p.1,p.2.1) - D) (u p).1 - weakSource c t (u p).2 = b (p.1,p.2.1) ∧
        (∀ z : r.Inner, (u p).2 z = ∫ y, p.2.2 (z,y) * comm χ s (u p).1 y ∂ν) ∧
        ∀ w y, (a (p.1,p.2.1) - D) w - weakSource c t y = b (p.1,p.2.1) →
          (∀ z : r.Inner, y z = ∫ d, p.2.2 (z,d) * comm χ s w d ∂ν) →
          w = (u p).1 := by
  obtain ⟨u,h,hp,he⟩ := joint_solution r a b m D c χ t s x ha hb hm hD hc unique planar
  refine ⟨u,h,hp,?_⟩
  filter_upwards [he] with p h'
  refine ⟨h'.1,h'.2.1,?_⟩
  intro w y hw hy
  have hx := r.reparametrize (comm χ s) (weakSource c t) (a (p.1,p.2.1) - D) p.2.2
    (b (p.1,p.2.1)) (u p) h'.1 h'.2.1 h'.2.2 w y hw hy
  exact congrArg Prod.fst hx.symm

end Rotating.Weak
#print axioms Rotating.Weak.chart_solution
