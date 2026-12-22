import MoveRead
noncomputable section
namespace Rotating.Weak
open MeasureTheory Shell Metric Filter Topology

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]


/-- Keep the equations and injectivity at every nearby pair of shell parameters.
This permits comparison of two coordinate descriptions of the same object. -/
theorem joint_solution (r : Annuli) {μ : Measure r.Inner} {ν : Measure r.Outer}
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
        Function.Injective (coupled (weakSource c t) (a (p.1,p.2.1) - D)
          (returnMap (comm χ s) p.2.2)) := by
  let A := fun p => a p - D
  have h0 : ∀ u, A (x,0) u = 0 → u = 0 := fun u e => unique u (sub_eq_zero.mp e)
  have h1 : Function.Surjective (A (x,0)) :=
    compact_shift _ (m+D) (hm.add hD) (by
      rw [show A (x,0) + (m+D) = a (x,0) + m by unfold A;abel];exact hc) h0
  have h2 : Function.Injective (A (x,0)) := by
    intro u v h
    exact sub_eq_zero.mp (h0 _ (by rw [map_sub,h,sub_self]))
  let L := ContinuousLinearEquiv.ofBijective (A (x,0))
    (LinearMap.ker_eq_bot.mpr h2) (LinearMap.range_eq_top.mpr h1)
  have e (f) : (a (x,0) - D) (L.symm f) = f := L.apply_symm_apply _
  have hA : AnalyticAt ℝ A (x,0) := ha.sub analyticAt_const
  let J := weakSource c t
  let B := comm χ s
  have h3 (v) : returnMap B (flat r.bands) (L.symm (J v)) = 0 := by
    apply ContinuousMap.ext
    intro z
    rw [return_integral]
    exact neg_eq_zero.mpr (planar.self_of_nhds _ v (Or.inl (e _)) z)
  have h4 : returnMap B (flat r.bands) (L.symm (b (x,0))) = 0 := by
    apply ContinuousMap.ext
    intro z
    rw [return_integral]
    exact neg_eq_zero.mpr (planar.self_of_nhds _ 0 (Or.inr (by rw [map_zero,add_zero]; exact e _)) z)
  obtain ⟨u,hu,_,hs⟩ := r.solve A b J B x L rfl hA hb h3 h4
  refine ⟨u,hu,?_,?_⟩
  · have hq : Tendsto (fun q => (q,r.base)) (𝓝 x) (𝓝 (x,r.base)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [planar,hq.eventually hs] with q hq' h
    have he : (a (q,0) - D) (u (q,r.base)).1 =
        b (q,0) + J (u (q,r.base)).2 := eq_add_of_sub_eq h.1
    have he' : (u (q,r.base)).2 = 0 := by
      apply ContinuousMap.ext
      intro z
      exact (h.2.1 z).trans (hq' _ _ (Or.inr he) z)
    exact ⟨he',by rwa [he',map_zero,add_zero] at he⟩
  filter_upwards [hs] with p hp
  exact ⟨hp.1,hp.2.1,hp.2.2.1⟩

end Rotating.Weak
#print axioms Rotating.Weak.joint_solution
