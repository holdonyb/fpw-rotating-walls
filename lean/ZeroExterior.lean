import CompactShell
import AvoidRadius

noncomputable section
namespace Rotating.Weak
open MeasureTheory Shell Metric Filter Topology

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The auxiliary scattered field in the outer collar is corrected by
η times the planar return from a third ring. Its signed contribution
to the PDE is minus this compact operator. -/
def correction {I Y : Type*} [MetricSpace I] [CompactSpace I] [MeasurableSpace I]
    [OpensMeasurableSpace I] [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {μ : Measure I} {ν : Measure Y}
    (S : Bands I Y) (η : Coeff I) (χ : Coeff Y) (t : LocalData V μ) (s : LocalData V ν) :
    V →L[ℝ] Dual V :=
  (weakSource η t).comp (transfer ((pairing ν).comp (comm χ s)) (flat S))

omit [CompleteSpace V] in
theorem correction_compact {I Y : Type*} [MetricSpace I] [CompactSpace I] [MeasurableSpace I]
    [OpensMeasurableSpace I] [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {μ : Measure I} {ν : Measure Y}
    (S : Bands I Y) (η : Coeff I) (χ : Coeff Y) (t : LocalData V μ) (s : LocalData V ν) :
    IsCompactOperator (correction S η χ t s) :=
  (compact_transfer ((pairing ν).comp (comm χ s)) (flat S)).clm_comp (weakSource η t)

/-- Zero trace at all boundaries after subtracting the incident lifting
and the outer collar correction. No DtN map or trace surjectivity enters. -/
theorem zero_family (r : Annuli) {μ : Measure r.Inner} {ν : Measure r.Outer}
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
    {n : ℕ} (hn : 3 ≤ n) :
    ∃ u : X × r.Params → V × C(r.Inner,ℂ),
      AnalyticAt ℝ u (x,r.base) ∧
      (∀ᶠ q in 𝓝 x, (u (q,r.base)).2 = 0 ∧ (a (q,0) - D) (u (q,r.base)).1 = b (q,0)) ∧
      (∀ᶠ z : ℝ × X in atTop ×ˢ 𝓝 x,
        let p := (z.2,r.physical hn z.1)
        a (z.2,z.1⁻¹) (u p).1 - D (u p).1 - weakSource c t (u p).2 = b (z.2,z.1⁻¹) ∧
        ∀ w : r.Inner, (u p).2 w = ∫ y, propagation n z.1 ‖w.val-y.val‖
          (w.val 1) (y.val 1) * comm χ s (u p).1 y ∂ν) ∧
      ∀ j : ℕ, ∃ δ C : ℝ, 0 < δ ∧ ∀ᶠ R : ℝ in atTop, ∀ v ∈ ball x δ,
        dist (iteratedFDeriv ℝ j u (v,r.physical hn R))
          (iteratedFDeriv ℝ j u (v,r.base)) ≤ C / Real.sqrt R := by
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
  refine ⟨u,hu,?_,?_,fun j => r.derivative_rate hn hu j⟩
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
  have ht : Tendsto (fun z : ℝ × X => (z.2,r.physical hn z.1)) (atTop ×ˢ 𝓝 x) (𝓝 (x,r.base)) :=
    tendsto_snd.prodMk_nhds ((r.radius_limit hn).comp tendsto_fst)
  filter_upwards [ht.eventually hs] with z hz
  exact ⟨hz.1,hz.2.1⟩

end Rotating.Weak
#print axioms Rotating.Weak.correction_compact
#print axioms Rotating.Weak.zero_family
