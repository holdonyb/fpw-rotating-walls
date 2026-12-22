import FeedbackSelect

noncomputable section
open Filter Topology Metric
open scoped NNReal
namespace Rotating
variable {X V Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- Take the iterated array limit in the same order as the planar construction.
The number of disks may depend on the amplitude. -/
theorem array_nondegenerate
    {S : X × V → Y} {v₀ : V} {A : X ≃L[ℝ] Y}
    (ha : AnalyticAt ℝ S (0,v₀))
    (href : HasFDerivAt (fun x => S (x,v₀)) A.toContinuousLinearMap 0)
    {G : V → X} {r R : ℝ} {K : ℝ≥0} (hr : 0 < r) (hpos : 0 < R)
    (hG : LipschitzOnWith K G (closedBall v₀ r)) (hg : G v₀ = 0)
    (hR : dist (G v₀) 0 + (K : ℝ) * r ≤ R)
    (hz : ∀ v ∈ closedBall v₀ r, S (G v,v) = 0)
    {Z : ℕ → Type*} [∀ N, NormedAddCommGroup (Z N)] [∀ N, NormedSpace ℝ (Z N)]
    {D : ℕ → (N : ℕ) → Z N →L[ℝ] V} {P : ℕ → (N : ℕ) → X → V →L[ℝ] Z N}
    {f : ℕ → ℕ → V} {F : ℕ → ℕ → X → Y} {B C : ℕ → ℝ≥0}
    {C₀ : ℝ} {e : ℕ → ℕ → ℝ}
    (he : ∀ᶠ M in atTop, Tendsto (e M) atTop (𝓝 0))
    (hb : ∀ᶠ M in atTop, ∀ᶠ N in atTop,
      ‖D M N‖ ≤ (B M : ℝ) ∧
      (∀ g ∈ closedBall (0:X) R, ‖P M N g‖ ≤ (FPW.feedbackRate (C M) N : ℝ)) ∧
      LipschitzOnWith (FPW.feedbackRate (C M) N) (P M N) (closedBall (0:X) R) ∧
      dist (f M N) v₀ ≤ C₀ / (M : ℝ) + e M N)
    (phys : ∀ᶠ M in atTop, ∀ᶠ N in atTop, ∀ g ∈ ball (0:X) R,
      DifferentiableAt ℝ (F M N) g ∧ ∀ u ∈ closedBall v₀ r,
        u = f M N + D M N (P M N g u) → F M N g = S (g,u)) :
    ∀ᶠ M in atTop, ∀ᶠ N in atTop, ∃ v ∈ closedBall v₀ r, G v ∈ ball (0:X) R ∧
      v = f M N + D M N (P M N (G v) v) ∧ F M N (G v) = 0 ∧
      ∃ A' : X ≃L[ℝ] Y, HasFDerivAt (F M N) A'.toContinuousLinearMap (G v) := by
  let l : Filter (ℕ × ℕ) := atTop.curry atTop
  let T := fun (p : ℕ × ℕ) g => (D p.1 p.2).comp (P p.1 p.2 g)
  let t := fun p : ℕ × ℕ => B p.1 * FPW.feedbackRate (C p.1) p.2
  have ht : Tendsto (fun i => (t i : ℝ)) l (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    apply eventually_curry_iff.mpr
    apply Eventually.of_forall
    intro M
    have h : Tendsto (fun N => (t (M,N) : ℝ)) atTop (𝓝 0) := by
      simpa only [t,NNReal.coe_mul,mul_zero] using
        (FPW.feedbackRate_tendsto (C M)).const_mul (B M : ℝ)
    exact Metric.tendsto_nhds.mp h ε hε
  have hf : Tendsto (fun p : ℕ × ℕ => f p.1 p.2) l (𝓝 v₀) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hm : ∀ᶠ M : ℕ in atTop, C₀ / (M : ℝ) < ε/2 :=
      (tendsto_natCast_atTop_atTop.const_div_atTop C₀).eventually_lt_const (half_pos hε)
    apply eventually_curry_iff.mpr
    filter_upwards [hm,he,hb] with M hM heM hbM
    filter_upwards [heM.eventually_lt_const (half_pos hε),hbM] with N hN hbN
    exact hbN.2.2.2.trans_lt (by linarith only [hM,hN])
  have hp : ∀ᶠ i in l, (∀ g ∈ closedBall (0:X) R, ‖T i g‖ ≤ (t i:ℝ)) ∧
      LipschitzOnWith (t i) (T i) (closedBall (0:X) R) := by
    apply eventually_curry_iff.mpr
    filter_upwards [hb] with M hM
    filter_upwards [hM] with N hN
    exact FPW.feedback_comp_bounds hN.1 hN.2.1 hN.2.2.1
  exact feedback_select (T := T) (F := fun i => F i.1 i.2) (t := t)
    ha href hr hpos hG hg hR hz hf ht (hp.mono fun _ h => h.1) (hp.mono fun _ h => h.2) phys

end Rotating
#print axioms Rotating.array_nondegenerate
