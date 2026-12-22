import FeedbackLip
import FPW.FeedbackAssembly
import Mathlib.Order.Filter.Curry

noncomputable section
open Filter Topology Metric
open scoped NNReal
namespace Rotating
variable {X V Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- Select the fixed point and prove invertibility there, with only a
Lipschitz estimate on the return. The field identity is needed on a ball. -/
theorem feedback_select {ι : Type*} {l : Filter ι}
    {S : X × V → Y} {v₀ : V} {A : X ≃L[ℝ] Y}
    (ha : AnalyticAt ℝ S (0,v₀))
    (href : HasFDerivAt (fun x => S (x,v₀)) A.toContinuousLinearMap 0)
    {G : V → X} {r R : ℝ} {K : ℝ≥0} (hr : 0 < r) (hpos : 0 < R)
    (hG : LipschitzOnWith K G (closedBall v₀ r)) (hg : G v₀ = 0)
    (hR : dist (G v₀) 0 + (K : ℝ) * r ≤ R)
    (hz : ∀ v ∈ closedBall v₀ r, S (G v,v) = 0)
    {f : ι → V} {T : ι → X → V →L[ℝ] V} {t : ι → ℝ≥0} {F : ι → X → Y}
    (hf : Tendsto f l (𝓝 v₀)) (ht : Tendsto (fun i => (t i : ℝ)) l (𝓝 0))
    (hT : ∀ᶠ i in l, ∀ g ∈ closedBall (0 : X) R, ‖T i g‖ ≤ (t i : ℝ))
    (hL : ∀ᶠ i in l, LipschitzOnWith (t i) (T i) (closedBall (0 : X) R))
    (phys : ∀ᶠ i in l, ∀ g ∈ ball (0:X) R, DifferentiableAt ℝ (F i) g ∧
      ∀ u ∈ closedBall v₀ r, u = f i + T i g u → F i g = S (g,u)) :
    ∀ᶠ i in l, ∃ v ∈ closedBall v₀ r, G v ∈ ball (0:X) R ∧
      v = f i + T i (G v) v ∧ F i (G v) = 0 ∧
      ∃ B : X ≃L[ℝ] Y, HasFDerivAt (F i) B.toContinuousLinearMap (G v) := by
  classical
  let D := fun i w => w ∈ closedBall v₀ r ∧ w = f i + T i (G w) w
  let v := fun i => if h : ∃ w, D i w then h.choose else v₀
  have hv : ∀ᶠ i in l, D i (v i) := by
    filter_upwards [FPW.feedback_eventually_existsUnique hr hG hR hT hL hf ht] with i hi
    have he : ∃ w, D i w := hi.exists
    simp only [v,dif_pos he]
    exact he.choose_spec
  have hs : Tendsto (fun i => dist (f i) v₀ + (t i:ℝ) * (‖v₀‖ + r)) l (𝓝 0) := by
    simpa using (hf.dist (tendsto_const_nhds (x := v₀))).add (ht.mul_const (‖v₀‖ + r))
  have hv' : Tendsto v l (𝓝 v₀) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hv,hT,hs.eventually_lt_const hε] with i hi hTi hei
    exact (congrArg (fun w => dist w v₀) hi.2).trans_lt
      ((FPW.feedback_dist_le hr hG hR hTi hi.1).trans_lt hei)
  have hx : Tendsto (fun i => G (v i)) l (𝓝 0) := by
    have hc := hG.continuousOn.continuousAt (closedBall_mem_nhds v₀ hr)
    simpa only [hg,Function.comp_def] using hc.tendsto.comp hv'
  have hb := hx.eventually (ball_mem_nhds (0:X) hpos)
  have hB : ∀ᶠ i in l, ∃ B : X ≃L[ℝ] Y,
      HasFDerivAt (F i) B.toContinuousLinearMap (G (v i)) := by
    apply feedback_lipschitz (T := T) (f := f) ha href hx hv' ht
    filter_upwards [hv,hb,phys,hT,hL,hs.eventually_lt_const hr,
      ht.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num)] with i hi hbi hpi hTi hLi hsi hti
    obtain ⟨hd,he⟩ := hpi _ hbi
    refine ⟨(t i).coe_nonneg,hi.2,he _ hi.1 hi.2,hd,?_⟩
    filter_upwards [isOpen_ball.mem_nhds hbi] with y hy
    have hy' := ball_subset_closedBall hy
    have hℓ := hLi.dist_le_mul y hy' _ (ball_subset_closedBall hbi)
    rw [dist_eq_norm,dist_eq_norm] at hℓ
    refine ⟨(hTi y hy').trans hti.le,hℓ,?_⟩
    have hg' : LipschitzOnWith 0 (fun _ : V => y) (closedBall v₀ r) :=
      (LipschitzWith.const y).lipschitzOnWith
    obtain ⟨u,⟨hu,heu⟩,_⟩ := FPW.feedback_existsUnique hr hg'
      (by simpa using mem_closedBall.mp hy') hTi hLi hsi
      (by simp only [NNReal.coe_zero,mul_zero,zero_mul,add_zero];linarith)
    exact ⟨u,heu,(hpi y hy).2 u hu heu⟩
  filter_upwards [hv,hb,phys,hB] with i hi hbi hpi hiB
  exact ⟨v i,hi.1,hbi,hi.2,((hpi _ hbi).2 _ hi.1 hi.2).trans (hz _ hi.1),hiB⟩

end Rotating
#print axioms Rotating.feedback_select
