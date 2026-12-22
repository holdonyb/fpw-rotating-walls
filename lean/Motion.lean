import FlatState

noncomputable section
namespace Rotating.Energy.Motion
open Set Filter Topology Metric
open scoped NNReal
set_option maxHeartbeats 165000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096

variable {X P : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [Nontrivial X] [CompleteSpace X] [NormedAddCommGroup P] [NormedSpace ℝ P]

def Moves (b : X → X) : Prop :=
  ∃ F : X ≃ₜ X, (∀ x, F x = x + b x) ∧ ContDiff ℝ 1 F ∧ ContDiff ℝ 1 F.symm

theorem small {b : X → X} (hb : ContDiff ℝ 1 b)
    (bd : ∀ x, ‖fderiv ℝ b x‖ ≤ 1/2) : Moves b := by
  have hd := hb.differentiable one_ne_zero
  have lip : LipschitzWith (1/2 : ℝ≥0) b := by
    apply lipschitzWith_of_nnnorm_fderiv_le hd
    intro x
    exact_mod_cast bd x
  let f : X → X := fun x => x + b x
  let e := ContinuousLinearEquiv.refl ℝ X
  have approx : ApproximatesLinearOn f (e : X →L[ℝ] X) univ (1/2) := by
    intro x _ y _
    change ‖x + b x - (y + b y) - (x-y)‖ ≤ _
    rw [show x + b x - (y + b y) - (x-y) = b x - b y by abel]
    exact lip.norm_sub_le x y
  have hc : (1/2:ℝ≥0) < ‖(e.symm : X →L[ℝ] X)‖₊⁻¹ := by
    change (1/2:ℝ≥0) < ‖ContinuousLinearMap.id ℝ X‖₊⁻¹
    norm_num
  let F := approx.toHomeomorph f (Or.inr hc)
  have hF : ContDiff ℝ 1 F := contDiff_id.add hb
  refine ⟨F,fun _ => rfl,hF,?_⟩
  have hlt (x : X) : ‖fderiv ℝ b x‖ < ‖(↑(1 : (X →L[ℝ] X)ˣ)⁻¹ : X →L[ℝ] X)‖⁻¹ := by
    simpa using (show ‖fderiv ℝ b x‖ < 1 by linarith [bd x])
  let D := fun x => ContinuousLinearEquiv.ofUnit
    (Units.add (1 : (X →L[ℝ] X)ˣ) (fderiv ℝ b x) (hlt x))
  apply F.contDiff_symm (f₀' := D) _ hF
  exact fun x => (hasFDerivAt_id (𝕜 := ℝ) x).add (hd x).hasFDerivAt

omit [Nontrivial X] [CompleteSpace X] in
theorem evaluate {A : X → P →L[ℝ] X} (h : ContDiff ℝ 1 A) (p : P) (x : X) :
    HasFDerivAt (fun z => A z p) ((fderiv ℝ A x).flip p) x :=
  ((ContinuousLinearMap.apply ℝ X p).hasFDerivAt.comp x
    (h.differentiable one_ne_zero x).hasFDerivAt)

omit [Nontrivial X] [CompleteSpace X] in
theorem uniform {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : X → Y} (h : ContDiff ℝ 1 A) (k : HasCompactSupport A) :
    ∃ M : ℝ, ∀ z, ‖fderiv ℝ A z‖ ≤ M := by
  exact (HasCompactSupport.fderiv ℝ k).exists_bound_of_continuous
    (h.continuous_fderiv one_ne_zero)

omit [Nontrivial X] [CompleteSpace X] in
theorem d_bound {A : X → P →L[ℝ] X} (h : ContDiff ℝ 1 A) (p : P) (z : X) :
    ‖fderiv ℝ (fun x => A x p) z‖ ≤ ‖fderiv ℝ A z‖ * ‖p‖ := by
  rw [(evaluate h p z).fderiv]
  have he := (fderiv ℝ A z).flip.le_opNorm p
  rw [ContinuousLinearMap.opNorm_flip] at he
  exact he

theorem family {A : X → P →L[ℝ] X} (h : ContDiff ℝ 1 A) (k : HasCompactSupport A) :
    ∀ᶠ p in 𝓝 (0:P), Moves (fun z => A z p) := by
  obtain ⟨M,hM⟩ := uniform h k
  have ht : ContinuousAt (fun p : P => M*‖p‖) 0 := continuousAt_const.mul continuous_norm.continuousAt
  have he : ∀ᶠ p in 𝓝 (0:P), M*‖p‖ < 1/2 := ht.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [he] with p hp
  have hc : ContDiff ℝ 1 (fun z => A z p) := h.clm_apply contDiff_const
  apply small hc
  intro z
  exact (d_bound h p z).trans ((mul_le_mul_of_nonneg_right (hM z) (norm_nonneg p)).trans hp.le)

end Rotating.Energy.Motion
#print axioms Rotating.Energy.Motion.family
