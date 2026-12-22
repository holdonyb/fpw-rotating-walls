import RingOperator

noncomputable section
namespace Rotating.Shell
open Filter Topology Set Real MeasureTheory

variable {X Y E : Type*} [TopologicalSpace X] [CompactSpace X]
  [TopologicalSpace Y] [CompactSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Bands (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] where
  D : C(X × Y,ℝ)
  y : C(X,ℝ)
  z : C(Y,ℝ)
  lo : ℝ
  hi : ℝ
  M : ℝ
  pos : 0 < lo
  sep : ∀ p, D p ∈ Icc lo hi
  left : ∀ x, -M ≤ y x
  right : ∀ u, -M ≤ z u

variable (S : Bands X Y)
def width (R : ℝ) (p : X × Y) := 2 * √((R + S.y p.1)*(R + S.z p.2))

theorem green_cont {Z : Type*} [TopologicalSpace Z] {d : Z → ℝ} {n : ℕ}
    (hn : 2 ≤ n) (hc : Continuous d) (hp : ∀ p, 0 < d p) :
    Continuous (fun p => green n (d p)) :=
  continuous_iff_continuousAt.mpr fun p =>
    ((profile n hn).first _ (hp p)).continuousAt.comp hc.continuousAt

def flat : C(X × Y,ℂ) :=
  ⟨fun p => green 2 (S.D p),green_cont (by decide) S.D.continuous
    (fun p => S.pos.trans_le (S.sep p).1)⟩

theorem prop_cont {n : ℕ} (hn : 3 ≤ n) (R : ℝ) :
    Continuous (fun p : X × Y => propagation n R (S.D p) (S.y p.1) (S.z p.2)) := by
  have hw : Continuous (width S R) := by unfold width; fun_prop
  let r := fun q : (X × Y) × ℝ => separation (S.D q.1) (width S R q.1) q.2
  have hr : Continuous r := by unfold r separation angleU; fun_prop
  have hg := green_cont (n := n) (by omega) hr (fun q => by
    have hp := S.pos.trans_le (S.sep q.1).1
    unfold r separation angleU
    positivity)
  let a := fun p θ => (angWeight (width S R p) (n-3) (fun _ => 1) θ : ℂ) *
    sampled green n (S.D p) (width S R p) θ
  have ha : Continuous (Function.uncurry a) := by
    apply Continuous.mul _ hg
    unfold angWeight chord
    fun_prop
  exact (continuous_const.mul (Complex.continuous_ofReal.comp hw)).mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := a) (μ := volume) ha 0 (π/2))

def curved {n : ℕ} (hn : 3 ≤ n) (R : ℝ) : C(X × Y,ℂ) :=
  ⟨_,prop_cont S hn R⟩

def applyKernel (B : E →L[ℝ] C(Y,ℂ) →L[ℝ] ℂ) (K : C(X × Y,ℂ)) (u : E) : C(X,ℂ) :=
  ⟨fun x => B u (K.curry x), (B u).continuous.comp K.curry.continuous⟩

def transfer (B : E →L[ℝ] C(Y,ℂ) →L[ℝ] ℂ) :
    C(X × Y,ℂ) →L[ℝ] E →L[ℝ] C(X,ℂ) := by
  refine (LinearMap.mk₂ ℝ (applyKernel B) ?_ ?_ ?_ ?_).mkContinuous₂ ‖B‖ ?_
  · intro K H u; ext x; exact map_add (B u) (K.curry x) (H.curry x)
  · intro c K u; ext x; exact map_smul (B u) c (K.curry x)
  · intro K u v; ext x; simp [applyKernel]
  · intro c K u; ext x; simp [applyKernel]
  · intro K u
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro x
    refine ((B u).le_opNorm (K.curry x)).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul (B.le_opNorm u) ((ContinuousMap.norm_le _ (norm_nonneg K)).mpr
      (fun y => K.norm_coe_le_norm (x,y))) (norm_nonneg _) (by positivity)

theorem kernel_rate {n : ℕ} (hn : 3 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℝ in atTop, ‖curved S hn R - flat S‖ ≤ C / √R := by
  obtain ⟨C,hC,h⟩ := ring_estimate (hi := S.hi) hn S.pos S.M
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with R hr
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro p
  exact hr _ (S.sep p) _ _ (S.left p.1) (S.right p.2)

theorem transfer_limit {n : ℕ} (hn : 3 ≤ n) (B : E →L[ℝ] C(Y,ℂ) →L[ℝ] ℂ) :
    Tendsto (fun R => transfer B (curved S hn R)) atTop (𝓝 (transfer B (flat S))) := by
  apply (transfer B).continuous.continuousAt.tendsto.comp
  rw [← tendsto_sub_nhds_zero_iff]
  obtain ⟨C,hC,h⟩ := kernel_rate S hn
  exact squeeze_zero_norm' h (tendsto_const_nhds.div_atTop tendsto_sqrt_atTop)

end Rotating.Shell
#print axioms Rotating.Shell.transfer_limit