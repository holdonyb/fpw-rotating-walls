import ZeroExterior
noncomputable section
namespace Rotating.Weak
open MeasureTheory Shell Metric Filter Topology FPW FPW.ModeBanach FPW.StripPacked EndTrace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Subtract the negative incident lifting on the complete central cylinder.
The first unknown then restricts to the total field there. Both the limiting
equation and the large-radius equations hold on neighborhoods of the shape. -/
theorem zero_critical (r : Annuli) {μ : Measure r.Inner} {ν : Measure r.Outer}
    (a : (Space × Point 2) × ℝ → V →L[ℝ] Dual V) (b : (Space × Point 2) × ℝ → Dual V)
    (m D : V →L[ℝ] Dual V)
    (c : Coeff r.Inner) (χ : Coeff r.Outer) (t : LocalData V μ) (s : LocalData V ν)
    (x : Space) (ha : AnalyticAt ℝ a ((x,0),0)) (hb : AnalyticAt ℝ b ((x,0),0))
    (hm : IsCompactOperator m) (hD : IsCompactOperator D)
    (hc : IsCoercive (a ((x,0),0) + m))
    (unique : ∀ u, a ((x,0),0) u = D u → u = 0)
    (planar : ∀ᶠ q in 𝓝 (x,0), ∀ u v, ((a (q,0) - D) u = weakSource c t v ∨
        (a (q,0) - D) u = b (q,0) + weakSource c t v) →
      ∀ z : r.Inner, (∫ y, green 2 ‖z.val-y.val‖ * comm χ s u y ∂ν) = 0)
    {n : ℕ} (hn : 3 ≤ n)
    {j K : ℕ} {L : ℝ} (hL : 0 < L) (hj : 1 ≤ j) (factor : ℝ)
    (T : V →L[ℝ] StripEndpoint) (P : V →L[ℝ] StripPacked (2*L))
    {g : Space × r.Params → Frame} {v : Space × r.Params → StripPacked (2*L)}
    (hg : ∀ q, q < j+1 → ∀ i, AnalyticAt ℝ (fun p => g p q i) (x,r.base))
    (hv : AnalyticAt ℝ v (x,r.base))
    (adm : Admissible (by linarith : 0 < 2*L) hj K (v (x,r.base))) :
    ∃ u : (Space × Point 2) × r.Params → V × C(r.Inner,ℂ),
      AnalyticAt ℝ u ((x,0),r.base) ∧
      (∀ᶠ q in 𝓝 (x,0), (u (q,r.base)).2 = 0 ∧ (a (q,0) - D) (u (q,r.base)).1 = b (q,0)) ∧
      (∀ᶠ z : ℝ × (Space × Point 2) in atTop ×ˢ 𝓝 (x,0),
        let p := (z.2,r.physical hn z.1)
        a (z.2,z.1⁻¹) (u p).1 - D (u p).1 - weakSource c t (u p).2 = b (z.2,z.1⁻¹) ∧
        ∀ w : r.Inner, (u p).2 w = ∫ y, propagation n z.1 ‖w.val-y.val‖
          (w.val 1) (y.val 1) * comm χ s (u p).1 y ∂ν) ∧
      let field := fun p => (u p).1
      let low := fun p : Space × r.Params => P (field ((p.1,0),p.2))
      let q := data (L := L) (j+1) T (field ∘ r.shift) g v low
      let F := Rotating.observe hL hj K factor ∘ q
      AnalyticAt ℝ q (x,r.base) ∧ AnalyticAt ℝ F (x,r.base) ∧
      ∃ δ C : ℝ, 0 < δ ∧ ∀ᶠ R : ℝ in atTop, ∀ y ∈ ball x δ,
        dist (jet F (y,r.physical hn R)) (jet F (y,r.base)) ≤ C / Real.sqrt R := by
  obtain ⟨u,hu,h0,hR,_⟩ := zero_family r a b m D c χ t s (x,0)
    ha hb hm hD hc unique planar hn
  exact ⟨u,hu,h0,hR,r.critical_limit hn hL hj factor T P hg
    (((ContinuousLinearMap.fst ℝ V C(r.Inner,ℂ)).analyticAt _).comp hu) hv adm⟩

end Rotating.Weak
#print axioms Rotating.Weak.zero_critical
