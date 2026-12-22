import GreenLocal
import FluxTest

noncomputable section
namespace Rotating
open MeasureTheory Filter Topology Set Metric
variable {n : ℕ} {φ : Wave n} {x : Point n}

def greenCurrent (φ : Wave n) (i : Fin n) : Wave n :=
  φ * partialD i (fundamental n) - fundamental n * partialD i φ

theorem current_smooth (hn : 2 ≤ n) (hc : ContDiff ℝ 2 φ)
    (i : Fin n) (x : Point n) (hx : x ≠ 0) : ContDiffAt ℝ 1 (greenCurrent φ i) x := by
  have hg : ContDiffAt ℝ 2 (fundamental n) x := by
    simpa [fundamental] using (profile n hn).smooth_off_pole hx 2
  have hd : ContDiffAt ℝ 1 (partialD i (fundamental n)) x :=
    (hg.fderiv_right (by norm_num : (1 : WithTop ℕ∞)+1 ≤ 2)).clm_apply contDiffAt_const
  exact (((hc.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffAt).mul hd).sub
    ((hg.of_le (by norm_num)).mul (partial_one hc i).contDiffAt)

theorem current_div (hn : 2 ≤ n) (hc : ContDiff ℝ 2 φ) (hx : x ≠ 0) :
    divergence (greenCurrent φ) x = fundamental n x * (-lap φ x - φ x) := by
  have hg : ContDiffAt ℝ 2 (fundamental n) x := by
    simpa [fundamental] using (profile n hn).smooth_off_pole hx 2
  have hp : lap (fundamental n) x + fundamental n x = 0 := lap_off_pole (profile n hn) hx
  have he : divergence (greenCurrent φ) x =
      φ x * lap (fundamental n) x - fundamental n x * lap φ x := by
    unfold divergence lap
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hd : ContDiffAt ℝ 1 (partialD i (fundamental n)) x :=
      (hg.fderiv_right (by norm_num : (1 : WithTop ℕ∞)+1 ≤ 2)).clm_apply contDiffAt_const
    have h1 := (hc.differentiable (by norm_num) x).hasFDerivAt.mul
      (hd.differentiableAt (by simp)).hasFDerivAt
    have h2 := (hg.differentiableAt (by norm_num)).hasFDerivAt.mul
      ((partial_one hc i).differentiable (by simp) x).hasFDerivAt
    rw [greenCurrent,(h1.sub h2).fderiv]
    simp only [sub_apply,add_apply,smul_apply,smul_eq_mul]
    unfold partialD
    ring
  rw [he,eq_neg_of_add_eq_zero_left hp]
  ring

theorem current_flux (hn : 2 ≤ n) (hx : x ≠ 0) :
    normalFlux (greenCurrent φ) x = poleSlope n ‖x‖ * φ x -
      ∑ i, poleValue n ‖x‖ * ((x i : ℂ) / ‖x‖) * partialD i φ x := by
  have h0 := norm_pos_iff.mpr hx
  have hr := Complex.ofReal_ne_zero.mpr h0.ne'
  have hg (i : Fin n) : partialD i (fundamental n) x =
      (x i : ℂ) * (greenD n ‖x‖ / ‖x‖) := by
    have h := radial_gradient (y := 0) hx (by simpa using (profile n hn).first ‖x‖ h0 :
      HasDerivAt (green n) (greenD n ‖x‖) ‖x-0‖) i
    simpa only [sub_zero,partialD,fundamental] using h
  have hid : poleSlope n ‖x‖ * φ x =
      ∑ i, ((x i : ℂ)^2 * (poleSlope n ‖x‖ * φ x / (‖x‖:ℂ)^2)) := by
    simp_rw [← Complex.ofReal_pow]
    rw [← Finset.sum_mul,← Complex.ofReal_sum,
      ← EuclideanSpace.real_norm_sq_eq, Complex.ofReal_pow]
    field_simp
  rw [normalFlux,hid,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [greenCurrent,Pi.sub_apply,Pi.mul_apply,hg,poleValue,poleSlope]
  have hG : fundamental n x = green n ‖x‖ := by simp [fundamental,onRadius]
  rw [hG]
  ring

theorem current_limit (hn : 2 ≤ n) (hc : ContDiff ℝ 2 φ) :
    Tendsto (normalFlux (greenCurrent φ)) (𝓝[≠] 0) (𝓝 (-φ 0)) := by
  have ht : Tendsto (fun x : Point n => ‖x‖) (𝓝[≠] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa using (continuous_norm.continuousWithinAt (x := (0:Point n))
      (s := {0}ᶜ)).tendsto,?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx using norm_pos_iff.mpr hx
  obtain ⟨hv,hd⟩ := green_unit_pole n hn
  have hb (i : Fin n) : Tendsto
      (fun x : Point n => poleValue n ‖x‖ * ((x i : ℂ) / ‖x‖) * partialD i φ x)
      (𝓝[≠] 0) (𝓝 0) := by
    have h0 : Tendsto (fun x : Point n => poleValue n ‖x‖ * ((x i : ℂ) / ‖x‖))
        (𝓝[≠] 0) (𝓝 0) := by
      apply squeeze_zero_norm' _ (show Tendsto (fun x => ‖poleValue n ‖x‖‖) _ (𝓝 0)
        by simpa using (hv.comp ht).norm)
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [norm_mul,norm_div,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs (‖x‖),
        abs_of_nonneg (norm_nonneg _)]
      exact mul_le_of_le_one_right (norm_nonneg _) ((div_le_one (norm_pos_iff.mpr hx)).mpr
        (PiLp.norm_apply_le x i))
    simpa using h0.mul ((partial_one hc i).continuous.continuousWithinAt
      (x := 0) (s := {0}ᶜ)).tendsto
  have hu := ((hd.comp ht).mul (hc.continuous.continuousWithinAt (x := 0)
    (s := {0}ᶜ)).tendsto).sub (tendsto_finsetSum Finset.univ (fun i _ => hb i))
  simp only [neg_one_mul,Finset.sum_const_zero,sub_zero] at hu
  apply hu.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx using (current_flux hn hx).symm

/-- Fundamental solution, including the singularity. -/
theorem weak_green (hn : 2 ≤ n) (hc : ContDiff ℝ 2 φ) (hs : HasCompactSupport φ) :
    (∫ x, green n ‖x‖ * (-lap φ x - φ x)) = φ 0 := by
  haveI : NeZero n := ⟨by omega⟩
  obtain ⟨h1,h2⟩ := lap_compact hc hs
  have h3 : Integrable (fun x => green n ‖x‖ * (-lap φ x - φ x)) := by
    have hi := (green_local hn).integrable_smul_right_of_hasCompactSupport
      (h1.neg.sub hc.continuous) (h2.neg.sub hs)
    simpa [fundamental,onRadius] using hi
  have he : divergence (greenCurrent φ) =ᵐ[volume] fun x => green n ‖x‖ * (-lap φ x - φ x) := by
    filter_upwards [show ∀ᵐ x : Point n, x ≠ 0 from by simp [ae_iff]] with x hx
    simpa [fundamental,onRadius] using current_div hn hc hx
  have hs' (i : Fin n) : HasCompactSupport (greenCurrent φ i) :=
    hs.mul_right.sub ((hs.fderiv_apply ℝ _).mul_left)
  have eq := punctured_div (by omega : 1 ≤ n) (current_smooth hn hc) hs' (h3.congr he.symm)
    (current_limit hn hc)
  rw [integral_congr_ae he,← sub_eq_add_neg,sub_eq_zero] at eq
  exact eq

end Rotating
#print axioms Rotating.weak_green