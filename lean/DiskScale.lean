import DiskObservation

noncomputable section
namespace Rotating.Energy
open MeasureTheory Set Metric Weak Filter Topology SchwartzMap
open scoped RealInnerProductSpace
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096

namespace Dilation

def dil (b : ℝ) (h : 0 < b) : Plane ≃L[ℝ] Plane where
  toFun x := b • x
  invFun x := b⁻¹ • x
  left_inv x := inv_smul_smul₀ h.ne' x
  right_inv x := smul_inv_smul₀ h.ne' x
  map_add' _ _ := smul_add _ _ _
  map_smul' _ _ := smul_comm _ _ _
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable {b : ℝ} (h : 0 < b)
def pull : Smooth →L[ℝ] Smooth := compCLMOfContinuousLinearEquiv ℝ (dil b h)

theorem pull_apply (f : Smooth) (x : Plane) : pull h f x = f (b • x) := rfl

theorem slope (i : Fin 2) (f : Smooth) :
    diff i (pull h f) = b • pull h (diff i f) := by
  ext x
  unfold diff pull
  rw [lineDerivOp_compCLMOfContinuousLinearEquiv]
  simp only [compCLMOfContinuousLinearEquiv_apply,Function.comp_apply,
    lineDerivOp_apply_eq_fderiv,smul_apply]
  change fderiv ℝ f (b • x) (b • _) = b • fderiv ℝ f (b • x) _
  rw [map_smul]

theorem pairing (f g : Smooth) :
    ⟪value (pull h f),value (pull h g)⟫ = (b^2)⁻¹ * ⟪value f,value g⟫ := by
  rw [square_pair,square_pair]
  have he := Measure.integral_comp_smul_of_nonneg (volume : Measure Plane)
    (fun x => ⟪f x,g x⟫) b (hR := h.le)
  rw [show Module.finrank ℝ Plane = 2 from finrank_euclideanSpace_fin,smul_eq_mul] at he
  exact he

theorem pair_grad (f g : Smooth) (i : Fin 2) :
    ⟪grad i (pull h f),grad i (pull h g)⟫ = ⟪grad i f,grad i g⟫ := by
  change ⟪value (diff i (pull h f)),value (diff i (pull h g))⟫ =
    ⟪value (diff i f),value (diff i g)⟫
  rw [slope,slope,map_smul,map_smul,real_inner_smul_left,real_inner_smul_right,pairing]
  field_simp

abbrev domain (b : ℝ) := ball (0 : Plane) b

theorem support_pull {f : Smooth} (hf : tsupport f ⊆ domain b) :
    tsupport (pull h f) ⊆ unitDisk := by
  intro x hx
  have he : b • x ∈ tsupport f :=
    tsupport_comp_subset_preimage f (dil b h).continuous hx
  have hn := hf he
  simp only [domain,mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos h] at hn
  simpa [unitDisk] using (mul_lt_mul_iff_right₀ h).mp (show b * ‖x‖ < b * 1 by simpa using hn)

theorem support_push {f : Smooth} (hf : tsupport f ⊆ unitDisk) :
    tsupport (pull (inv_pos.mpr h) f) ⊆ domain b := by
  intro x hx
  have he : b⁻¹ • x ∈ tsupport f :=
    tsupport_comp_subset_preimage f (dil _ (inv_pos.mpr h)).continuous hx
  have hn := hf he
  simp only [unitDisk,mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h)] at hn
  simpa [domain] using (inv_mul_lt_iff₀ h).mp hn

theorem graph_norm (f : Smooth) :
    ‖graph (pull h f)‖^2 = ‖graph f‖^2 + ((b^2)⁻¹-1) * ‖value f‖^2 := by
  simp only [← real_inner_self_eq_norm_sq,PiLp.inner_apply,Fintype.sum_option]
  change ⟪value (pull h f),value (pull h f)⟫ + (∑ i, ⟪grad i (pull h f),grad i (pull h f)⟫) =
    (⟪value f,value f⟫ + (∑ i, ⟪grad i f,grad i f⟫)) + _
  simp_rw [pairing h,pair_grad h]
  ring

theorem contraction (hb : 1 ≤ b) (f g : Smooth) :
    dist (graph (pull h f)) (graph (pull h g)) ≤ dist (graph f) (graph g) := by
  rw [dist_eq_norm,dist_eq_norm,← map_sub,← map_sub,← map_sub]
  have he := graph_norm h (f-g)
  have hi : (b^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hi) (sq_nonneg ‖value (f-g)‖),
    norm_nonneg (graph (f-g))]

theorem approximants {Ω : Set Plane} (u : H Ω) :
    ∃ f : ℕ → Smooth, ∃ hf : ∀ i, tsupport (f i) ⊆ Ω,
      Tendsto (fun i => ofSmooth (f i) (hf i)) atTop (𝓝 u) := by
  have hu : u.val ∈ closure (denseGraph Ω : Set Bundle) := u.property
  obtain ⟨x,hx,ht⟩ := mem_closure_iff_seq_limit.mp hu
  change ∀ i, ∃ f : Smooth, tsupport f ⊆ Ω ∧ graph f = x i at hx
  choose f hf he using hx
  refine ⟨f,hf,tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  change Tendsto (fun i => dist (graph (f i)) u.val) atTop (𝓝 0)
  simp_rw [he]
  exact tendsto_iff_dist_tendsto_zero.mp ht

theorem smooth_pair {f g : Smooth} (hf : tsupport f ⊆ domain b)
    (hg : tsupport g ⊆ domain b) :
    operator b (ofSmooth (pull h f) (support_pull h hf))
      (ofSmooth (pull h g) (support_pull h hg)) =
    helm (domain b) (ofSmooth f hf) (ofSmooth g hg) := by
  rw [disk_apply,helm_apply]
  change (∑ i, ⟪grad i (pull h f),grad i (pull h g)⟫) -
    b^2 * ⟪value (pull h f),value (pull h g)⟫ =
    (∑ i, ⟪grad i f,grad i g⟫) - ⟪value f,value g⟫
  simp_rw [pair_grad h,pairing h]
  field_simp

theorem transport (hb : 1 ≤ b) (u : H (domain b)) :
    ∃ v : Disk, ‖restrictValue unitDisk v‖^2 = (b^2)⁻¹ * ‖restrictValue (domain b) u‖^2 ∧
      ∀ g : Smooth, ∀ hg : tsupport g ⊆ domain b,
      operator b v (ofSmooth (pull h g) (support_pull h hg)) =
        helm (domain b) u (ofSmooth g hg) := by
  obtain ⟨f,hf,ht⟩ := approximants u
  let w (i : ℕ) : Disk := ofSmooth (pull h (f i)) (support_pull h (hf i))
  have hc : CauchySeq w := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq ε hε
    exact ⟨N,fun m hm n hn => (contraction h hb (f m) (f n)).trans_lt (hN m hm n hn)⟩
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨v,?_,?_⟩
  · have hl := (((restrictValue unitDisk).continuous.tendsto _).comp hv).norm.pow 2
    have hr := (((restrictValue (domain b)).continuous.tendsto _).comp ht).norm.pow 2
    apply tendsto_nhds_unique hl
    refine (hr.const_mul ((b^2)⁻¹)).congr (fun i => ?_)
    change (b^2)⁻¹ * ‖value (f i)‖^2 = ‖value (pull h (f i))‖^2
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,pairing h]
  · intro g hg
    have hl := ((operator b).flip (ofSmooth (pull h g) (support_pull h hg))).continuous
    have hr := ((helm (domain b)).flip (ofSmooth g hg)).continuous
    exact tendsto_nhds_unique ((hl.tendsto _).comp hv)
      (((hr.tendsto _).comp ht).congr
        (fun i => (smooth_pair h (hf i) hg).symm))

theorem no_mode (hb : 1 ≤ b) (hi : Function.Injective (operator b))
    (u : H (domain b)) (hu : helm (domain b) u = 0) : u = 0 := by
  have hp : 0 < b := by linarith
  obtain ⟨v,hv,he⟩ := transport hp hb u
  have hz : operator b v = 0 := by
    ext w
    refine graph_induction (p := fun a => operator b v a = (0 : Dual Disk) a)
      (isClosed_eq (operator b v).continuous (0 : Dual Disk).continuous) ?_ w
    intro f hf
    have hw := he (pull (inv_pos.mpr hp) f) (support_push hp hf)
    have hr : pull hp (pull (inv_pos.mpr hp) f) = f := by
      ext x
      rw [pull_apply,pull_apply,inv_smul_smul₀ hp.ne']
    rw [hu] at hw
    have eq : ofSmooth (pull hp (pull (inv_pos.mpr hp) f))
        (support_pull hp (support_push hp hf)) = ofSmooth f hf :=
      Subtype.ext (congrArg graph hr)
    rw [eq] at hw
    exact hw
  have h0 := hi (hz.trans (map_zero _).symm)
  rw [h0,map_zero,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at hv
  have ha := (mul_eq_zero.mp hv.symm).resolve_left (by positivity)
  exact value_injective _ ((norm_eq_zero.mp (sq_eq_zero_iff.mp ha)).trans (map_zero _).symm)

theorem as_equiv {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] (A : X →L[ℝ] Dual X) (hA : Function.Injective A) (hB : Function.Surjective A) :
    ∃ L : X ≃L[ℝ] Dual X, ∀ u, L u = A u :=
  ⟨ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hA)
    (LinearMap.range_eq_top.mpr hB),fun _ => rfl⟩

theorem physical_disk (R : ℝ) :
    ∃ b > max R 1, ∃ L : H (domain b) ≃L[ℝ] Dual (H (domain b)),
      ∀ u, L u = helm (domain b) u := by
  obtain ⟨b,hb,L,hL⟩ := disk_inverse (max R 1)
  have h := (max_lt_iff.mp hb).1
  have hi : Function.Injective (operator b) := by
    rw [← funext hL]
    exact L.injective
  have hz := no_mode (max_lt_iff.mp h).2.le hi
  obtain ⟨hm,hc⟩ := shifted (domain b) isBounded_ball
  have hs := compact_shift (helm (domain b)) _ hm hc hz
  have ht : Function.Injective (helm (domain b)) := by
    intro x y e
    exact sub_eq_zero.mp (hz (x-y) (by rw [map_sub,e,sub_self]))
  exact ⟨b,h,as_equiv (X := H (domain b)) (helm (domain b)) ht hs⟩

end Dilation
end Rotating.Energy
#print axioms Rotating.Energy.Dilation.physical_disk
