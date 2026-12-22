import Exterior.Mixed
import Exterior.Free
import Rotating.Limit

noncomputable section
namespace Rotating
open Filter Topology Set MeasureTheory FPW.ModeBanach FPW.StripPacked FPW.WallProjection

variable {n s K : ℕ} {L : ℝ}
theorem from_compact_source {d : Point n} (hn : 2 ≤ n)
    (inner outer : Set (Point n)) (sc : Wave n) (hL : 0 < L) (hs : 1 ≤ s)
    (v : Column hL hs K) (nonempty : inner.Nonempty) (nested : inner ⊂ outer)
    (strict : closure inner ⊂ closure outer)
    (hc : ContinuousOn (total 1 d sc) innerᶜ)
    (hz : ∀ x ∈ frontier inner, total 1 d sc x = 0)
    (hd : ContDiffOn ℝ 2 (total 1 d sc) (closure inner)ᶜ)
    (hp : ∀ x ∈ (closure inner)ᶜ, lap (total 1 d sc) x + total 1 d sc x = 0)
    {μ : Measure (Point n)} {f : Wave n} (hf : Integrable f μ)
    {M : ℝ} (hm : 0 ≤ M) (hy : ∀ᵐ y ∂μ, ‖y‖ ≤ M)
    {R : ℝ} (he : ∀ x : Point n, R < ‖x‖ → sc x = ∫ y, f y * green n ‖x-y‖ ∂μ)
    (geom : (∀ θ, middleValue L (s+1) v.packed θ = 0) → admissible inner ∧ admissible outer)
    (slope : (v.du 1 L).re ≠ 0)
    (trace : ∀ x ∈ frontier outer, x ∈ frontier inner ∨
      ∃ (θ : ℝ) (a : ℂ), a ≠ 0 ∧ total 1 d sc x = a * middleValue L (s+1) v.packed θ) :
    ∃ t : Trial 1 d hL hs K, t.column = v := by
  obtain ⟨ho,ha⟩ := physical_tail hn hf hm hy he
  exact ⟨⟨inner,outer,sc,sourceFar μ f (greenAmp n),nonempty,nested,strict,
    ⟨hc,hz,hd,by simpa using hp,ho,ha⟩,v,geom,slope,trace⟩,rfl⟩

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Shape limits required by eventual_collision follow from analyticity
in the independent parameters, evaluated on a converging sequence. -/
theorem analytic_collision {k c : ℝ} {d : Point n}
    (hL : 0 < L) (hs : 1 ≤ s) (hc : c ≠ 0) (x : Space) (w : W)
    (q : Space × W → Inputs L) (hq : AnalyticAt ℝ q (x,w))
    (ha : Admissible (by linarith : 0 < 2*L) hs K (q (x,w)).1)
    (hz : observe hL hs K c (q (x,w)) = 0)
    (A : Space ≃L[ℝ] Space)
    (reg : HasFDerivAt (fun g => observe hL hs K c (q (g,w))) A.toContinuousLinearMap x)
    (t : ℕ → W) (ht : Tendsto t atTop (𝓝 w))
    (phys : ∀ᶠ z : ℕ × Space in atTop ×ˢ 𝓝 x, ∃ v : Trial k d hL hs K,
       q (z.2,t z.1) = (v.column.coeff,v.column.low,v.column.outer)) :
    collision k d := by
  let Q := fun i g => q (g,t i)
  let p := fun g => q (g,w)
  have hq' : DifferentiableAt ℝ p x :=
    hq.differentiableAt.comp x (differentiableAt_id.prodMk (differentiableAt_const w))
  have ho : AnalyticAt ℝ (observe hL hs K c) (p x) := observe_analytic hL hs K c (p x) ha
  have hc' := ho.hasStrictFDerivAt.hasFDerivAt.comp x hq'.hasFDerivAt
  change HasFDerivAt (observe hL hs K c ∘ p) A.toContinuousLinearMap x at reg
  have hd := hc'.unique reg
  obtain ⟨h1,h2⟩ := shape_limit hq ht
  refine eventual_collision hL hs hc x (q (x,w)) ha hz (fderiv ℝ p x) A hd Q
    (fun z => fderiv ℝ (Q z.1) z.2) h1 h2 ?_
  have ht' : Tendsto (fun z : ℕ × Space => (z.2,t z.1)) (atTop ×ˢ 𝓝 x) (𝓝 (x,w)) :=
    tendsto_snd.prodMk_nhds (ht.comp tendsto_fst)
  filter_upwards [phys,ht'.eventually hq.eventually_analyticAt] with z hv he
  have h : DifferentiableAt ℝ (Q z.1) z.2 :=
    he.differentiableAt.comp z.2 (differentiableAt_id.prodMk (differentiableAt_const _))
  exact ⟨h.hasFDerivAt,hv⟩

end Rotating
