import LineODE
import LineRadiation

noncomputable section
namespace Rotating.Line
open FPW Filter Topology Real Set

variable {D : ℝ} {A : ℂ}

theorem B_rad (A : ℂ) (hd : 0 < D) :
    ‖B A D - Complex.I * D * F A D‖ ≤ 2 * ‖A‖ := by
  apply le_of_tendsto ((Blim A hd.le).sub ((Wlim A hd).const_mul (Complex.I * D))).norm
  filter_upwards [eventually_gt_atTop (0:ℝ)] with U h using radiation A D h

def wr (A : ℂ) (D : ℝ) :=
  B A D * hankel0 D - F A D * ((D:ℂ) * hankel0D D)

theorem wr_der (A : ℂ) (hd : 0 < D) : HasDerivAt (wr A) 0 D := by
  have he := ((hasDerivAt_id' D).ofReal_comp.mul (hasDerivAt_hankel0D hd))
  have hh := ((Bder A hd).mul (hasDerivAt_hankel0 hd)).sub ((Fder A hd).mul he)
  convert! hh using 1
  rw [Complex.ofReal_one,Pi.mul_apply]
  have := Complex.ofReal_ne_zero.mpr hd.ne'
  field_simp
  linear_combination F A D * hankel0_ode hd

theorem wr_bound (A : ℂ) (hd : 0 < D) :
    ‖wr A D‖ ≤ 2 * ‖A‖ * (‖hankelGamma‖ / √D) +
      (4 * ‖A‖ / √D) * (‖hankelGamma‖ / (2 * √D)) := by
  have he : wr A D = (B A D - Complex.I * D * F A D) * hankel0 D -
      F A D * ((D:ℂ) * (hankel0D D - Complex.I * hankel0 D)) := by unfold wr; ring
  rw [he]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
  apply add_le_add
  · exact mul_le_mul (B_rad _ hd) (hankel0_bound hd) (norm_nonneg _) (by positivity)
  · have h := line_decay hd (Flim A hd)
    rw [mul_comm] at h
    have h1 := (le_div_iff₀ (sqrt_pos_of_pos hd)).mpr h
    refine mul_le_mul h1 ?_ (by positivity) (by positivity)
    apply (mul_le_mul_of_nonneg_left (hankel0_radiation hd) hd.le).trans
    exact le_of_eq (by field_simp)

theorem wr_zero (A : ℂ) (hd : 0 < D) : wr A D = 0 := by
  obtain ⟨C,hC⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero
    (isPreconnected_Ioi (a := 0)) (f := wr A)
    (fun d h => (wr_der A h).differentiableAt.differentiableWithinAt)
    (fun d h => (wr_der A h).deriv)
  rw [hC D hd]
  have ht := tendsto_sqrt_atTop
  have h := ((tendsto_const_nhds.div_atTop ht :
    Tendsto (fun d => ‖hankelGamma‖ / √d) atTop (𝓝 0)).const_mul (2*‖A‖)).add
    ((tendsto_const_nhds.div_atTop ht :
      Tendsto (fun d => 4*‖A‖/√d) atTop (𝓝 0)).mul
    (tendsto_const_nhds.div_atTop (ht.const_mul_atTop (by norm_num : (0:ℝ) < 2)) :
      Tendsto (fun d => ‖hankelGamma‖/(2*√d)) atTop (𝓝 0)))
  rw [mul_zero,mul_zero,add_zero] at h
  apply norm_le_zero_iff.mp
  apply ge_of_tendsto h
  filter_upwards [eventually_gt_atTop (0:ℝ)] with d hd'
  rw [← hC d hd']
  exact wr_bound A hd'

theorem identity (A : ℂ) (hd : 0 < D) : F A D = -A * hankel0 D := by
  let v := fun d => F A d / hankel0 d
  have h (d : ℝ) (hp : 0 < d) : HasDerivAt v 0 d := by
    have h0 := (Fder A hp).div (hasDerivAt_hankel0 hp) (hankel0_ne_zero hp)
    have he := wr_zero A hp
    unfold wr at he
    convert! h0 using 1
    symm
    apply div_eq_zero_iff.mpr
    left
    have := Complex.ofReal_ne_zero.mpr hp.ne'
    field_simp
    linear_combination he
  obtain ⟨c,hc⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero
    (isPreconnected_Ioi (a := (0:ℝ))) (f := v)
    (fun d hd => (h d hd).differentiableAt.differentiableWithinAt)
    (fun d hd => (h d hd).deriv)
  have hf (d : ℝ) (hp : 0 < d) : F A d = c * hankel0 d :=
    (div_eq_iff (hankel0_ne_zero hp)).mp (hc d hp)
  have ht : Tendsto (B A) (𝓝[>] 0) (𝓝 c) := by
    have hs := hankel_slope.const_mul c
    rw [mul_one] at hs
    apply hs.congr'
    filter_upwards [self_mem_nhdsWithin] with d h
    have he := wr_zero A h
    rw [wr,hf d h,sub_eq_zero] at he
    apply mul_right_cancel₀ (hankel0_ne_zero h)
    rw [he]; ring
  rw [hf D hd,tendsto_nhds_unique ht (Bzero A)]

theorem line_green {D : ℝ} (hd : 0 < D) :
    Tendsto (lineCut (1/(4*(π:ℂ))) D) atTop (𝓝 (green 2 D / 2)) := by
  have h := Flim (1/(4*(π:ℂ))) hd
  rw [identity _ hd] at h
  change Tendsto _ _ (𝓝 (cyl stepC D / 2))
  rw [cyl,abs_of_pos hd,stepC]
  convert! h using 2
  ring

theorem green_rate {lo hi : ℝ} (hl : 0 < lo) (n : ℕ) (hn : 3 ≤ n) :
    Rate angularArea (sampled green) (green 2) lo hi n (fun _ => 1) :=
  rate_from_line (A := 1/(4*(π:ℂ))) green_data hl rfl rfl (fun _ h => line_green h) n hn

end Rotating.Line
#print axioms Rotating.Line.green_rate