import SpectralRead
noncomputable section
namespace Rotating.Shape.Spectral
open Set Filter Topology Metric FPW FPW.ModeBanach FPW.CenterParameters FPW.StripPacked
open Energy Energy.Meridian Energy.PlaneTransfer
open scoped Real ComplexConjugate
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 85000
set_option synthInstance.maxSize 4096

open WarpCylinder

theorem exact_weight (x : ℝ) (n : ℤ) :
    stripWeight T (stripFreq n) x * Real.exp ((n:ℝ)*x) ≤ height T n := by
  rw [stripWeight,← Real.exp_add,stripFreq_eq]
  rcases le_total 0 (n:ℝ) with hn|hn
  · rw [abs_of_nonneg hn]
    refine le_trans (Real.exp_le_exp.mpr ?_) (height_ge_exp T n)
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by unfold stripDepth;linarith [min_le_right x (T-x)]) hn
  rw [abs_of_nonpos hn]
  refine le_trans (Real.exp_le_one_iff.mpr ?_) (height_ge_one T n)
  have ha := mul_le_mul_of_nonneg_left (show stripDepth T x ≤ x from min_le_left _ _)
    (neg_nonneg.mpr hn)
  linarith

def unshifted (g : StripEndpoint) (n : ℤ) (x : ℝ) :=
  Real.exp ((n:ℝ)*x) • shapeCoeff T s g n

theorem unshifted_bound (g : StripEndpoint) :
    stripB T 5 (unshifted g) ∧ stripBNorm T 5 (unshifted g) ≤ ‖g‖ := by
  have hc (n : ℤ) : ContinuousOn (unshifted g n) (Icc 0 T) := by unfold unshifted;fun_prop
  have he (n : ℤ) : stripColumn T 5 (unshifted g) n ≤
      1 * (shapeWeight T s n * ‖shapeCoeff T s g n‖) := by
    have hb : stripModeSup T (stripFreq n) (unshifted g n) ≤
        height T n * ‖shapeCoeff T s g n‖ := by
      apply stripModeSup_le hT
      intro x _
      rw [unshifted,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (exact_weight x n) (norm_nonneg _)
    rw [one_mul,shapeWeight,mul_assoc]
    exact mul_le_mul (pow_le_pow_right₀ (stripBracket_one_le _) (by decide : 5 ≤ s)) hb
      (stripModeSup_nonneg hT _ (hc n)) (pow_nonneg (stripBracket_nonneg _) _)
  have h := strip_l2_bound (u := fun n => shapeWeight T s n * ‖shapeCoeff T s g n‖)
    (v := stripColumn T 5 (unshifted g)) zero_le_one (shapeCoeff_data T s g)
    (fun n => ⟨stripColumn_nonneg hT 5 hc n,he n⟩)
  exact ⟨⟨hc,h.1⟩,h.2.trans_eq (by rw [one_mul];exact shapeCoeff_size T s g)⟩

def source : StripEndpoint →L[ℂ] Band := by
  let F : StripEndpoint →ₗ[ℂ] Band :=
    { toFun := fun g => pack hT (unshifted_bound g).1
      map_add' := by
        intro g h
        apply raw_ext 5
        intro n x hx
        rw [raw_pack _ _ _ hx,raw_add,raw_pack _ _ _ hx,raw_pack _ _ _ hx]
        simp only [unshifted,shapeCoeff_add,smul_add]
      map_smul' := by
        intro c g
        apply raw_ext 5
        intro n x hx
        rw [RingHom.id_apply,raw_pack _ _ _ hx,raw_smul,raw_pack _ _ _ hx]
        simp only [unshifted,shapeCoeff_smul]
        exact smul_comm _ c _ }
  refine F.mkContinuous 1 (fun g => ?_)
  change ‖pack hT (unshifted_bound g).1‖ ≤ _
  rw [pack_norm,one_mul]
  exact (unshifted_bound g).2

def shaped : Space →L[ℝ] Band :=
  (source.restrictScalars ℝ).comp (WallSolution.shapeMap hL.le s)

theorem shaped_raw (g : Space) (n : ℤ) {x : ℝ} (hx : x ∈ Icc 0 T) :
    raw 5 (shaped g) n x = Real.exp ((n:ℝ)*x) • WarpCylinder.coeff L s g n := by
  change raw 5 (pack hT (unshifted_bound (WallSolution.shapeMap hL.le s g)).1) n x = _
  rw [raw_pack _ _ _ hx,unshifted,WallSolution.shapeMap_coeff]

theorem shaped_value (g : Space) {x : ℝ} (hx : x ∈ Icc 0 T) (θ : ℝ) :
    value (shaped g) x θ = jet (WarpCylinder.coeff L s g) 0 (WarpCylinder.coord x θ) := by
  apply tsum_congr
  intro n
  have he := exp_split n (WarpCylinder.coord x θ)
  rw [coord_re,coord_im] at he
  rw [shaped_raw _ _ hx,Complex.real_smul,mode,pow_zero,one_mul,← he]
  ring

end Rotating.Shape.Spectral
#print axioms Rotating.Shape.Spectral.shaped_value
