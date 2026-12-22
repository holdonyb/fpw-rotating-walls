import FPW.Counterexample
import FeedbackArray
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
Lipschitz estimate on the return. The conclusion tests any differentiable
field agreeing with the feedback locally at the selected shape. -/
theorem germ_select {ι : Type*} {l : Filter ι}
    {S : X × V → Y} {v₀ : V} {A : X ≃L[ℝ] Y}
    (ha : AnalyticAt ℝ S (0,v₀))
    (href : HasFDerivAt (fun x => S (x,v₀)) A.toContinuousLinearMap 0)
    {G : V → X} {r R : ℝ} {K : ℝ≥0} (hr : 0 < r) (hpos : 0 < R)
    (hG : LipschitzOnWith K G (closedBall v₀ r)) (hg : G v₀ = 0)
    (hR : dist (G v₀) 0 + (K : ℝ) * r ≤ R)
    (hz : ∀ v ∈ closedBall v₀ r, S (G v,v) = 0)
    {f : ι → V} {T : ι → X → V →L[ℝ] V} {t : ι → ℝ≥0}
    (hf : Tendsto f l (𝓝 v₀)) (ht : Tendsto (fun i => (t i : ℝ)) l (𝓝 0))
    (hT : ∀ᶠ i in l, ∀ g ∈ closedBall (0 : X) R, ‖T i g‖ ≤ (t i : ℝ))
    (hL : ∀ᶠ i in l, LipschitzOnWith (t i) (T i) (closedBall (0 : X) R)) :
    ∀ᶠ i in l, ∃ v ∈ closedBall v₀ r, G v ∈ ball (0:X) R ∧
      v = f i + T i (G v) v ∧ S (G v,v) = 0 ∧
      (∀ᶠ y in 𝓝 (G v), ∃ u ∈ closedBall v₀ r, u = f i + T i y u ∧
        ∀ w, w = f i + T i y w → w = u) ∧
      ∀ F : X → Y, DifferentiableAt ℝ F (G v) →
        (∀ᶠ y in 𝓝 (G v), ∀ u ∈ closedBall v₀ r, u = f i + T i y u → F y = S (y,u)) →
        F (G v) = 0 ∧ ∃ B : X ≃L[ℝ] Y, HasFDerivAt F B.toContinuousLinearMap (G v) := by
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
  let I := {p : ι × (X → Y) // DifferentiableAt ℝ p.2 (G (v p.1)) ∧
    (∀ᶠ y in 𝓝 (G (v p.1)), ∀ u ∈ closedBall v₀ r,
      u = f p.1 + T p.1 y u → p.2 y = S (y,u))}
  let π := fun p : I => p.val.1
  have hp : Tendsto π (comap π l) l := tendsto_comap
  have hB : ∀ᶠ p in comap π l, ∃ B : X ≃L[ℝ] Y,
      HasFDerivAt p.val.2 B.toContinuousLinearMap (G (v (π p))) := by
    apply feedback_lipschitz (T := T ∘ π) (f := f ∘ π)
      ha href (hx.comp hp) (hv'.comp hp) (ht.comp hp)
    filter_upwards [hp.eventually hv,hp.eventually hb,hp.eventually hT,hp.eventually hL,
      hp.eventually (hs.eventually_lt_const hr),
      hp.eventually (ht.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num))]
      with p hi hbi hTi hLi hsi hti
    let i := π p
    obtain ⟨hd,he⟩ := p.property
    refine ⟨(t i).coe_nonneg,hi.2,he.self_of_nhds _ hi.1 hi.2,hd,?_⟩
    filter_upwards [isOpen_ball.mem_nhds hbi,he] with y hy hpy
    have hy' := ball_subset_closedBall hy
    have hℓ := hLi.dist_le_mul y hy' _ (ball_subset_closedBall hbi)
    rw [dist_eq_norm,dist_eq_norm] at hℓ
    refine ⟨(hTi y hy').trans hti.le,hℓ,?_⟩
    have hg' : LipschitzOnWith 0 (fun _ : V => y) (closedBall v₀ r) :=
      (LipschitzWith.const y).lipschitzOnWith
    obtain ⟨u,⟨hu,heu⟩,_⟩ := FPW.feedback_existsUnique hr hg'
      (by simpa using mem_closedBall.mp hy') hTi hLi hsi
      (by simp only [NNReal.coe_zero,mul_zero,zero_mul,add_zero];linarith)
    exact ⟨u,heu,hpy u hu heu⟩
  filter_upwards [hv,hb,eventually_comap.mp hB,hT,hL,hs.eventually_lt_const hr,
    ht.eventually_lt_const (show (0:ℝ) < 1 by norm_num)] with i hi hbi hiB hTi hLi hsi hti
  refine ⟨v i,hi.1,hbi,hi.2,hz _ hi.1,?_,fun F hF he =>
    ⟨(he.self_of_nhds _ hi.1 hi.2).trans (hz _ hi.1),?_⟩⟩
  · filter_upwards [isOpen_ball.mem_nhds hbi] with y hy
    have hy' := ball_subset_closedBall hy
    have hg' : LipschitzOnWith 0 (fun _ : V => y) (closedBall v₀ r) :=
      (LipschitzWith.const y).lipschitzOnWith
    obtain ⟨u,⟨hu,heu⟩,_⟩ := FPW.feedback_existsUnique hr hg'
      (by simpa using mem_closedBall.mp hy') hTi hLi hsi (by simpa using hti)
    refine ⟨u,hu,heu,?_⟩
    intro w hw
    have hsub : w-u = T i y (w-u) := by
      rw [map_sub]
      exact (congrArg₂ (· - ·) hw heu).trans (add_sub_add_left_eq_sub _ _ _)
    by_contra hne
    have hb' := (T i y).le_opNorm (w-u)
    rw [← hsub] at hb'
    exact (not_lt_of_ge hb') (mul_lt_of_lt_one_left (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
      ((hTi y hy').trans_lt hti))
  · exact hiB ⟨(i,F),hF,he⟩ rfl

/-- Take the iterated array limit in the same order as the planar construction.
The number of disks may depend on the amplitude. -/
theorem germ_array
    {S : X × V → Y} {v₀ : V} {A : X ≃L[ℝ] Y}
    (ha : AnalyticAt ℝ S (0,v₀))
    (href : HasFDerivAt (fun x => S (x,v₀)) A.toContinuousLinearMap 0)
    {G : V → X} {r R : ℝ} {K : ℝ≥0} (hr : 0 < r) (hpos : 0 < R)
    (hG : LipschitzOnWith K G (closedBall v₀ r)) (hg : G v₀ = 0)
    (hR : dist (G v₀) 0 + (K : ℝ) * r ≤ R)
    (hz : ∀ v ∈ closedBall v₀ r, S (G v,v) = 0)
    {Z : ℕ → Type*} [∀ N, NormedAddCommGroup (Z N)] [∀ N, NormedSpace ℝ (Z N)]
    {D : ℕ → (N : ℕ) → Z N →L[ℝ] V} {P : ℕ → (N : ℕ) → X → V →L[ℝ] Z N}
    {f : ℕ → ℕ → V} {B C : ℕ → ℝ≥0}
    {C₀ : ℝ} {e : ℕ → ℕ → ℝ}
    (he : ∀ᶠ M in atTop, Tendsto (e M) atTop (𝓝 0))
    (hb : ∀ᶠ M in atTop, ∀ᶠ N in atTop,
      ‖D M N‖ ≤ (B M : ℝ) ∧
      (∀ g ∈ closedBall (0:X) R, ‖P M N g‖ ≤ (FPW.feedbackRate (C M) N : ℝ)) ∧
      LipschitzOnWith (FPW.feedbackRate (C M) N) (P M N) (closedBall (0:X) R) ∧
      dist (f M N) v₀ ≤ C₀ / (M : ℝ) + e M N) :
    ∀ᶠ M in atTop, ∀ᶠ N in atTop, ∃ v ∈ closedBall v₀ r, G v ∈ ball (0:X) R ∧
      v = f M N + D M N (P M N (G v) v) ∧ S (G v,v) = 0 ∧
      (∀ᶠ y in 𝓝 (G v), ∃ u ∈ closedBall v₀ r, u = f M N + D M N (P M N y u) ∧
        ∀ w, w = f M N + D M N (P M N y w) → w = u) ∧
      ∀ F : X → Y, DifferentiableAt ℝ F (G v) →
        (∀ᶠ y in 𝓝 (G v), ∀ u ∈ closedBall v₀ r,
          u = f M N + D M N (P M N y u) → F y = S (y,u)) →
        F (G v) = 0 ∧ ∃ B' : X ≃L[ℝ] Y, HasFDerivAt F B'.toContinuousLinearMap (G v) := by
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
  exact germ_select (T := T) (t := t)
    ha href hr hpos hG hg hR hz hf ht (hp.mono fun _ h => h.1) (hp.mono fun _ h => h.2)

end Rotating
#print axioms Rotating.germ_array


/-! Separate check against the full pinned planar library. -/
noncomputable section
namespace FPW.RegularInput
open Set Filter Metric HankelArray ModeBanach
open scoped Topology Real NNReal

variable {w : WallProblem V}

set_option maxHeartbeats 1600000 in
theorem finite_germ {c : ℝ} {H : ℕ → ℂ}
    (hw : w.LocalLaws) (hc : Coordinates w) (ht : Transfer w.L w.b c H)
    (hΦ : AnalyticAt ℝ w.Φ (0,w.v₀)) (hbase : w.Φ (0,w.v₀) = 0)
    (hd : DirectionalFormula w.L w.b c H (weight w.s) w.Φ w.v₀)
    {L : ℝ} {y : Space → LogTheta → ℂ} {b : LogTheta → ℂ}
    {T U : Space → V →L[ℝ] LogCircleL2}
    {A B W : ℝ≥0} (hL : 0 ≤ L)
    (hdata : CenterReturnData (closedBall (0:Space) w.gRadius) L y b T U A B W)
    (hs : TwoLayerField w y b T U) :
    ∀ᶠ M : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      Usable M w.A N ∧ RingGeometry M (2*w.A) N ∧
      Nonempty (w.ArrayLaws M N (fullK w.A M N) (centerReturn M N L y b T U)
        (freeState w.A M N)) ∧
      ∃ g ∈ ball (0:Space) w.gRadius, ∃ v ∈ ball w.v₀ w.vRadius,
        traceBound w.s * ‖g‖ ≤ 1/8 ∧ (w.a+w.b)*(traceBound w.s * ‖g‖) ≤ (w.b-w.a)/4 ∧
        v = freeState w.A M N + fullK w.A M N (centerReturn M N L y b T U g v) ∧
        w.Φ (g,v) = 0 ∧
        (∀ᶠ a in 𝓝 g, ∃ u ∈ ball w.v₀ w.vRadius,
          u = freeState w.A M N + fullK w.A M N (centerReturn M N L y b T U a u) ∧
          ∀ u', u' = freeState w.A M N + fullK w.A M N (centerReturn M N L y b T U a u') → u' = u) ∧
        ∀ F : Space → Space, DifferentiableAt ℝ F g →
          (∀ᶠ a in 𝓝 g, ∀ u ∈ ball w.v₀ w.vRadius,
            u = freeState w.A M N + fullK w.A M N (centerReturn M N L y b T U a u) →
            F a = w.Φ (a,u)) → F g = 0 ∧
        ∃ D : Space ≃L[ℝ] Space, HasFDerivAt F D.toContinuousLinearMap g := by
  have hA := (hw.a_pos.trans hw.ab).trans_le hw.bA
  have hp := center_samples_eventually hL hdata hs
  have href := shape_hasFDerivAt ht (weight_pos w.s) hΦ hd
  obtain ⟨G,ρ,δ,K,hG⟩ := implicitWall_exists hΦ hbase href
  have hsize := (eventually_small_wall_bounds (X := Space) hw.ab (traceBound w.s)).and
    (ball_mem_nhds (0 : Space) hw.g_pos : ∀ᶠ g in 𝓝 (0 : Space), g ∈ ball 0 w.gRadius)
  obtain ⟨R,hR,hfit⟩ := nhds_basis_closedBall.eventually_iff.mp hsize
  have hsub : closedBall (0:Space) R ⊆ closedBall 0 w.gRadius :=
    fun _ hx => ball_subset_closedBall (hfit hx).2
  let r := min (min (δ/2) (w.vRadius/2)) (R/((K:ℝ)+1))
  have hδ := hG.input_pos
  have hV := hw.v_pos
  have hr : 0 < r := by unfold r;positivity
  have hle : (K:ℝ)*r ≤ R := by
    have ht : r ≤ R/((K:ℝ)+1) := min_le_right _ _
    have hm := (le_div_iff₀ (by positivity : 0 < (K:ℝ)+1)).mp ht
    nlinarith
  have hd' : closedBall w.v₀ r ⊆ ball w.v₀ δ := closedBall_subset_ball
    ((min_le_of_left_le (min_le_left _ _)).trans_lt (half_lt_self hδ))
  have hv' : closedBall w.v₀ r ⊆ ball w.v₀ w.vRadius := closedBall_subset_ball
    ((min_le_of_left_le (min_le_right _ _)).trans_lt (half_lt_self hV))
  have h := Rotating.germ_array
    (Z := Traces) (D := fun M : ℕ => fullK w.A M) (f := fun M : ℕ => freeState w.A M)
    (P := fun M : ℕ => fun N => centerReturn M N L y b T U)
    (B := fun M : ℕ => couplingBound w.A M) (C := fun _ => centerReturnConst A B W)
    (e := fun M : ℕ => couplingError w.A M) (C₀ := focusBound w.A)
    hΦ href hr hR (hG.lipschitz.mono hd') hG.at_base
    (by simpa [hG.at_base] using hle) (fun v hv => hG.projected_zero v (hd' hv))
    (Eventually.of_forall (fun _ => error_tendsto _ _)) (by
      filter_upwards [hp,eventually_gt_atTop 0] with M hM hm
      have hm' : (0:ℝ) < M := by exact_mod_cast hm
      filter_upwards [hM,eventually_usable hm' hA,free_estimate hm' hA] with N hN h₁ h₂
      exact ⟨feedback_norm h₁,fun g hg => hN.2.1 g (hsub hg),hN.2.2.mono hsub,
        by rw [hc.base_input]; exact h₂⟩)
  filter_upwards [h,hp,eventually_gt_atTop 0] with M hM hM' hm
  have hm' : (0:ℝ) < M := by exact_mod_cast hm
  filter_upwards [hM,hM',eventually_usable hm' hA,eventually_ringGeometry hm' (2*w.A)]
    with N hN hP hU hring
  obtain ⟨v,hv,hg,he,hz,hsol,hD⟩ := hN
  obtain ⟨⟨h1,h2⟩,h3⟩ := hfit (ball_subset_closedBall hg)
  exact ⟨hU,hring,array_laws hc hU hP.1,G v,h3,v,hv' hv,h1,h2,he,
    hz,hsol.mono (fun _ h => by
      obtain ⟨u,hu,h⟩ := h
      exact ⟨u,hv' hu,h⟩),fun F hd he' => hD F hd
      (he'.mono fun _ h u hu => h u (hv' hu))⟩

end FPW.RegularInput
#print axioms FPW.RegularInput.finite_germ

/- The choice of center and densities follows FPW.CenterCoupling,
FPW.WallProblemCenter and FPW.Counterexample from the planar project. -/
namespace FPW.RegularInput
open Set Filter Metric HankelArray ModeBanach
open scoped Topology Real NNReal

def Selected (w : WallProblem V) : Prop :=
  w.LocalLaws ∧ Coordinates w ∧ ∃ P : ℕ → (N : ℕ) → Space → V →L[ℝ] Traces N,
    ∀ᶠ M : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      Usable M w.A N ∧ RingGeometry M (2*w.A) N ∧
      Nonempty (w.ArrayLaws M N (fullK w.A M N) (P M N)
        (freeState w.A M N)) ∧
      ∃ g ∈ ball (0:Space) w.gRadius, ∃ v ∈ ball w.v₀ w.vRadius,
        traceBound w.s * ‖g‖ ≤ 1/8 ∧ (w.a+w.b)*(traceBound w.s * ‖g‖) ≤ (w.b-w.a)/4 ∧
        v = freeState w.A M N + fullK w.A M N (P M N g v) ∧
        w.Φ (g,v) = 0 ∧
        (∀ᶠ a in 𝓝 g, ∃ u ∈ ball w.v₀ w.vRadius,
          u = freeState w.A M N + fullK w.A M N (P M N a u) ∧
          ∀ u', u' = freeState w.A M N + fullK w.A M N (P M N a u') → u' = u) ∧
        ∀ F : Space → Space, DifferentiableAt ℝ F g →
          (∀ᶠ a in 𝓝 g, ∀ u ∈ ball w.v₀ w.vRadius,
            u = freeState w.A M N + fullK w.A M N (P M N a u) →
            F a = w.Φ (a,u)) → F g = 0 ∧
        ∃ D : Space ≃L[ℝ] Space, HasFDerivAt F D.toContinuousLinearMap g

variable {w : WallProblem V}
  {L : ℝ} {y : Space → LogTheta → ℂ} {b : LogTheta → ℂ}
  {T U : Space → V →L[ℝ] LogCircleL2}

theorem choose_smaller {c : ℝ} {H : ℕ → ℂ}
    (hw : w.LocalLaws) (hc : Coordinates w) (ht : Transfer w.L w.b c H)
    (hΦ : AnalyticAt ℝ w.Φ (0,w.v₀)) (hbase : w.Φ (0,w.v₀) = 0)
    (hd : DirectionalFormula w.L w.b c H (weight w.s) w.Φ w.v₀)
    (hs : TwoLayerField w y b T U) (hL : 0 ≤ L)
    {r : ℝ} (hr : 0 < r) {A B W : ℝ≥0}
    (hdata : CenterReturnData (closedBall (0:Space) r) L y b T U A B W) :
    Selected (smallerShape w r) := by
  let w' := smallerShape w r
  have h₁ : closedBall (0:Space) w'.gRadius ⊆ closedBall (0:Space) w.gRadius :=
    closedBall_subset_closedBall (min_le_left _ _)
  have h₂ : closedBall (0:Space) w'.gRadius ⊆ closedBall (0:Space) r :=
    closedBall_subset_closedBall (min_le_right _ _)
  have hd' : CenterReturnData (closedBall (0:Space) w'.gRadius) L y b T U A B W :=
    ⟨fun g hg => hdata.moving g (h₂ hg), hdata.fixed,
      fun g hg g' hg' => hdata.displacement g (h₂ hg) g' (h₂ hg'),
      fun g hg => hdata.first g (h₂ hg), fun g hg => hdata.second g (h₂ hg),
      hdata.first_lip.mono h₂, hdata.second_lip.mono h₂⟩
  have hs' : TwoLayerField w' y b T U := fun g hg => hs g (h₁ hg)
  exact ⟨smallerShape_laws hw hr,smallerShape_coordinates hc r,
    fun M : ℕ => fun N => centerReturn M N L y b T U,
    finite_germ (smallerShape_laws hw hr) (smallerShape_coordinates hc r)
      ht hΦ hbase hd hL hd' hs'⟩

theorem choose_layers {c : ℝ} {H : ℕ → ℂ}
    (hw : w.LocalLaws) (hc : Coordinates w) (ht : Transfer w.L w.b c H)
    (hΦ : AnalyticAt ℝ w.Φ (0,w.v₀)) (hbase : w.Φ (0,w.v₀) = 0)
    (hd : DirectionalFormula w.L w.b c H (weight w.s) w.Φ w.v₀)
    (hs : 4 ≤ w.s) (hT : AnalyticAt ℝ T 0) (hU : AnalyticAt ℝ U 0)
    (hfield : TwoLayerField w (IncidentWallBasis.y w.a hw.L_pos.le hs)
      (diskSource 0 (w.a/2)) T U) :
    ∃ r, Selected (smallerShape w r) := by
  obtain ⟨r, hr, _, _, _, hdata⟩ :=
    centerReturnData_of_analytic hw.a_pos hw.L_pos.le hs hT hU
  exact ⟨r,choose_smaller hw hc ht hΦ hbase hd hfield (by linarith [hw.a_pos]) hr hdata⟩

end FPW.RegularInput

namespace FPW.CenterParameters
open Filter Set Topology Metric ModeBanach RegularInput
variable {ρ : Density} {S : Space → RegularInput.V → Field}

theorem choose_nominal
    (hσ : ∀ g v, S g v = sigma g (WallDiagonal.outer (ρ g v)) (WallDiagonal.inner (ρ g v)))
    (hρ : AnalyticAt ℝ ρ 0) (hi : InnerCondition ρ) (hr : Rotates ρ)
    (hzero : S 0 (base (4*A)) = 0)
    (hdir : WallSolution.PhysicalDirections L b C d R s
      (nominal S 1 1).u (base (4*A))) :
    ∃ rg r δ ε, Selected (smallerShape ((nominal S rg 1).withResidual hL d r δ) ε) := by
  obtain ⟨rg, _, hp⟩ := nominal_physical hσ hr
  let w := nominal S rg 1
  have hobs : w.OuterData := outerData w ρ hρ rfl rfl rfl rfl hσ
  have hbase : w.BaseCollar := nominal_base rg 1 hzero
  have hcy : w.LocalCylinder := nominal_localCylinder rg 1 hσ hi
  obtain ⟨r, δ, _, _, hw, hΦ, hz, hd⟩ :=
    w.withResidual_bessel transfer (hp 1 one_pos) gap_eq hs jb hbase hcy hobs hdir
  let W := w.withResidual hL d r δ
  have hc : Coordinates W := ⟨rfl,rfl,rfl⟩
  refine ⟨rg,r,δ,?_⟩
  refine choose_layers (w := W) hw hc transfer hΦ hz hd hs
    (returnDensity_analytic WallDiagonal.outer hρ)
    (returnDensity_analytic WallDiagonal.inner hρ) ?_
  intro g _ v _ x _
  exact congrFun (hσ g v) x


def chosenWall (rg r δ ε : ℝ) :=
  smallerShape ((nominal (centerField (WallObservation.density (4*A) hs)) rg 1).withResidual hL d r δ) ε

/-- No free planar hypotheses. Each finite selected shape works for any
differentiable trace that locally represents the same feedback solution. -/
theorem actual_centers : ∃ rg r δ ε, Selected (chosenWall rg r δ ε) := by
  have hD : b < 4*A := by linarith only [hb,h2bA]
  have haD : a < 4*A := hab.trans hD
  exact choose_nominal (ρ := WallObservation.density (4*A) hs) (S := centerField _)
    (fun _ _ => rfl) (WallObservation.density_analytic haD hs)
    (CenterRotation.eventually_inner_zero haD hL.le hs)
    (CenterRotation.eventually_ρ_rotate haD hL.le hs)
    (WallObservation.solution_zero hD hs) (WallObservation.directions hD hs)

end FPW.CenterParameters
#print axioms FPW.CenterParameters.actual_centers
