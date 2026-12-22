import Rotating.Four
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Turn the radial derivative recursion into an angular recursion and
reduce every even-dimensional estimate to a bound on the planar kernel. -/
noncomputable section
namespace Rotating
open Filter Real Topology

def separation (D H θ : ℝ) := √(D^2 + H^2 * angleU θ)

def sampled (g : ℕ → ℝ → ℂ) (n : ℕ) (D H θ : ℝ) := g n (separation D H θ)

structure RadialData (a : ℕ → ℝ) (g : ℕ → ℝ → ℂ) : Prop where
  circle : a 4 = 2 * π
  area : ∀ n : ℕ, 3 ≤ n → ((n-2 : ℕ) : ℝ) * a (n+2) = 2 * π * a n
  deriv : ∀ n : ℕ, 2 ≤ n → ∀ r : ℝ, 0 < r →
    HasDerivAt (g n) (-2 * (π : ℂ) * r * g (n+2) r) r

variable {a : ℕ → ℝ} {g : ℕ → ℝ → ℂ}
theorem separation_pos {D : ℝ} (hd : 0 < D) (H θ : ℝ) : 0 < separation D H θ := by
  unfold separation angleU
  positivity

theorem RadialData.rule (h : RadialData a g) {n : ℕ} (hn : 2 ≤ n)
    {D : ℝ} (hd : 0 < D) (H θ : ℝ) :
    HasDerivAt (sampled g n D H)
      ((-2 * (π : ℂ) * H) * chord H θ * sampled g (n+2) D H θ) θ := by
  have hu : HasDerivAt angleU (2 * sin θ * cos θ) θ := by
    simpa [angleU] using! (Real.hasDerivAt_sin θ).pow 2
  have hh : 0 < D^2 + H^2 * angleU θ := by unfold angleU; positivity
  have hs : HasDerivAt (separation D H) (H * chord H θ / separation D H θ) θ := by
    have he := ((hu.const_mul (H^2)).const_add (D^2)).sqrt hh.ne'
    convert! he using 1
    unfold chord separation
    ring
  have hr := separation_pos hd H θ
  have hg := (h.deriv n hn _ hr).scomp θ hs
  convert! hg using 1
  change _ = (H * chord H θ / separation D H θ) •
    (-2 * (π : ℂ) * separation D H θ * g (n+2) (separation D H θ))
  have hne := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [Complex.real_smul,Complex.ofReal_div,Complex.ofReal_mul]
  unfold sampled
  field_simp


theorem RadialData.data (h : RadialData a g) : DescentData a (sampled g) where
  area := h.area
  cont := by
    intro n hn D H hd _
    exact continuous_iff_continuousAt.mpr fun θ => (h.rule (by omega : 2 ≤ n) hd H θ).continuousAt
  radial := by
    intro n hn D H hd _ θ
    exact h.rule (by omega) hd H θ

theorem RadialData.four_rate (h : RadialData a g) {lo hi : ℝ} (hl : 0 < lo)
    {B : ℝ} (hB : 0 < B)
    (decay : ∀ r : ℝ, lo ≤ r → √r * ‖g 2 r‖ ≤ B)
    (p : ℝ → ℝ) (hp : Generated p) : Rate a (sampled g) (g 2) lo hi 4 p := by
  have hq : ContDiff ℝ 1 p := by simpa using hp.smooth 1
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0:ℝ) 1) hq.continuous_deriv_one.continuousOn
  have hm := (norm_nonneg _).trans (hM 0 ⟨le_rfl,zero_le_one⟩)
  refine ⟨(|p 1| + (M+1)*π)*B,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with H hH
  intro D hD
  have hd := hl.trans_le hD.1
  have bound : ∀ θ ∈ Set.Icc (0:ℝ) (π/2), |sin θ| * ‖sampled g 2 D H θ‖ ≤ B / √H := by
    intro θ _
    let r := separation D H θ
    have hr : 0 < r := separation_pos hd H θ
    have hr2 : r^2 = D^2 + H^2 * sin θ ^ 2 := by
      unfold r separation angleU
      rw [Real.sq_sqrt (by positivity)]
    have hDr : D ≤ r := by nlinarith [sq_nonneg (H * sin θ)]
    have ht : H * |sin θ| ≤ r := by
      have hs : (H * |sin θ|)^2 ≤ r^2 := by rw [mul_pow,sq_abs,hr2]; nlinarith
      nlinarith
    have hroot : √H * |sin θ| ≤ √r := by
      have hsq : (√H * |sin θ|)^2 ≤ (√r)^2 := by
        rw [mul_pow,Real.sq_sqrt hH.le,Real.sq_sqrt hr.le]
        exact (mul_le_mul_of_nonneg_left (pow_le_of_le_one (abs_nonneg _) (abs_sin_le_one θ)
          (by norm_num : (2:ℕ) ≠ 0)) hH.le).trans ht
      nlinarith [Real.sqrt_nonneg r]
    rw [le_div_iff₀ (by positivity : 0 < √H),mul_comm,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hroot (norm_nonneg _)).trans (decay r (hD.1.trans hDr))
  have hm' : ∀ u ∈ Set.Icc (0:ℝ) 1, |_root_.deriv p u| ≤ M+1 := by
    intro u hu
    simpa [Real.norm_eq_abs] using (hM u hu).trans (le_add_of_nonneg_right zero_le_one)
  have hh := four_bound H hp (h.data.cont 4 (by decide) D H hd hH)
    (h.rule (le_refl 2) hd H) (by positivity : 0 ≤ M+1) (by positivity : 0 ≤ B / √H) hm' bound
  have hzero : sampled g 2 D H 0 = g 2 D := by simp [sampled,separation,angleU,Real.sqrt_sq hd.le]
  rw [hzero,← mul_div_assoc] at hh
  unfold meridianIntegral
  rw [h.circle,Complex.ofReal_mul,Complex.ofReal_ofNat]
  exact hh

end Rotating

