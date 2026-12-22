import ShellSolve
import WeakCut

noncomputable section
namespace Rotating.Weak
open Shell MeasureTheory Filter Topology Set Metric
variable {X E V D : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]

/-- The planar vanishing assumption is only for the equation at zero
inverse radius. No solution family, convergence, admissibility of
large-radius systems or solution operator is given as input. -/
theorem shell_family (r : Annuli) {μ : Measure r.Inner} {ν : Measure r.Outer}
    (a : X × ℝ → E →L[ℝ] Dual V) (tr : E →L[ℝ] D) (g : X × ℝ → D)
    (ι : V →L[ℝ] E) (m : V →L[ℝ] Dual V)
    (c : Coeff r.Inner) (χ : Coeff r.Outer) (t : LocalData V μ) (s : LocalData E ν)
    (x : X) (ha : AnalyticAt ℝ a (x,0)) (hg : AnalyticAt ℝ g (x,0))
    (onto : Function.Surjective tr) (inj : Function.Injective ι)
    (zero : ∀ v, tr (ι v) = 0)
    (hm : IsCompactOperator m) (hc : IsCoercive ((a (x,0)).comp ι + m))
    (unique : ∀ e, a (x,0) e = 0 → tr e = 0 → e = 0)
    (planar : ∀ u v, a (x,0) u = weakSource c t v → (tr u = 0 ∨ tr u = g (x,0)) →
      ∀ z : r.Inner, (∫ y, green 2 ‖z.val-y.val‖ * comm χ s u y ∂ν) = 0)
    {n : ℕ} (hn : 3 ≤ n) :
    ∃ u : X × r.Params → E × C(r.Inner,ℂ),
      AnalyticAt ℝ u (x,r.base) ∧
      (u (x,r.base)).2 = 0 ∧
      (∀ᶠ z : ℝ × X in atTop ×ˢ 𝓝 x,
        let p := (z.2,r.physical hn z.1)
        a (z.2,z.1⁻¹) (u p).1 = weakSource c t (u p).2 ∧
        tr (u p).1 = g (z.2,z.1⁻¹) ∧
        ∀ w : r.Inner, (u p).2 w = ∫ y, propagation n z.1 ‖w.val-y.val‖
          (w.val 1) (y.val 1) * comm χ s (u p).1 y ∂ν) ∧
      ∀ j : ℕ, ∃ δ C : ℝ, 0 < δ ∧ ∀ᶠ R : ℝ in atTop, ∀ v ∈ ball x δ,
        dist (iteratedFDeriv ℝ j u (v,r.physical hn R))
          (iteratedFDeriv ℝ j u (v,r.base)) ≤ C / Real.sqrt R := by
  let A := fun p => (a p).prod tr
  let b := fun p => ((0:Dual V),g p)
  let J := (weakSource c t).prod (0 : C(r.Inner,ℂ) →L[ℝ] D)
  let B := comm χ s
  obtain ⟨L,hL⟩ := with_trace (a (x,0)) tr ι m onto inj zero hm hc unique
  have hA : AnalyticAt ℝ A (x,0) := by
    let P : ((E →L[ℝ] Dual V) × (E →L[ℝ] D)) →L[ℝ] (E →L[ℝ] Dual V × D) :=
      (ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := E) (F := Dual V)
        (G := D) ℝ).toContinuousLinearEquiv.toContinuousLinearMap
    exact (ContinuousLinearMap.analyticAt (F := E →L[ℝ] Dual V × D) P _).comp (ha.prod (analyticAt_const (v := tr)))
  have hb : AnalyticAt ℝ b (x,0) := analyticAt_const.prod hg
  have eq (p : Dual V × D) : A (x,0) (L.symm p) = p := by
    unfold A
    rw [← hL]; exact L.apply_symm_apply _
  have h1 (v) : returnMap B (flat r.bands) (L.symm (J v)) = 0 := by
    have h := eq (J v)
    apply ContinuousMap.ext
    intro z
    rw [return_integral]
    exact neg_eq_zero.mpr (planar _ v (congrArg Prod.fst h) (Or.inl (congrArg Prod.snd h)) z)
  have h2 : returnMap B (flat r.bands) (L.symm (b (x,0))) = 0 := by
    have h := eq (b (x,0))
    apply ContinuousMap.ext
    intro z
    rw [return_integral]
    apply neg_eq_zero.mpr
    apply planar _ 0 _ (Or.inr (congrArg Prod.snd h)) z
    rw [map_zero]
    exact congrArg Prod.fst h
  obtain ⟨u,hu,h0,hs⟩ := r.solve A b J B x L hL.symm hA hb h1 h2
  refine ⟨u,hu,by rw [h0],?_,fun j => r.derivative_rate hn hu j⟩
  have ht : Tendsto (fun z : ℝ × X => (z.2,r.physical hn z.1)) (atTop ×ˢ 𝓝 x) (𝓝 (x,r.base)) :=
    tendsto_snd.prodMk_nhds ((r.radius_limit hn).comp tendsto_fst)
  filter_upwards [ht.eventually hs] with z hz
  have he := eq_add_of_sub_eq hz.1
  refine ⟨?_,?_,hz.2.1⟩
  · have h := congrArg Prod.fst he
    simpa only [A,J,b,ContinuousLinearMap.prod_apply,Prod.fst_add,zero_add,Annuli.physical] using h
  · have h := congrArg Prod.snd he
    simpa only [A,J,b,ContinuousLinearMap.prod_apply,Prod.snd_add,zero_apply,
      add_zero,Annuli.physical] using h

end Rotating.Weak
#print axioms Rotating.Weak.shell_family