import Rotating.Descent
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Uniform estimates propagate from n=3 and n=4. The kernel convention uses
the area of S^(n-3) and angular integration over the half angle. -/
noncomputable section
namespace Rotating
open Real Filter Topology

theorem Generated.smooth {p : ℝ → ℝ} (hp : Generated p) (k : ℕ) :
    ContDiff ℝ k p := by
  induction hp generalizing k with
  | one => exact contDiff_const
  | @next p m _ ih =>
    have h0 := ih k
    have h1 : ContDiff ℝ k (deriv p) := by
      apply ContDiff.deriv'
      exact_mod_cast ih (k+1)
    unfold step
    fun_prop

def meridianIntegral (a : ℕ → ℝ) (G : ℕ → ℝ → ℝ → ℝ → ℂ)
    (n : ℕ) (p : ℝ → ℝ) (D H : ℝ) : ℂ :=
  (a n : ℂ) * H * angular H (n-3) p (G n D H)

structure DescentData (a : ℕ → ℝ) (G : ℕ → ℝ → ℝ → ℝ → ℂ) : Prop where
  area : ∀ n : ℕ, 3 ≤ n → ((n-2 : ℕ) : ℝ) * a (n+2) = 2 * π * a n
  cont : ∀ n : ℕ, 3 ≤ n → ∀ D H : ℝ, 0 < D → 0 < H → Continuous (G n D H)
  radial : ∀ n : ℕ, 3 ≤ n → ∀ D H : ℝ, 0 < D → 0 < H → ∀ θ,
    HasDerivAt (G n D H) ((-2 * (π : ℂ) * H) * chord H θ * G (n+2) D H θ) θ

variable {a : ℕ → ℝ} {G : ℕ → ℝ → ℝ → ℝ → ℂ}
theorem DescentData.lower (h : DescentData a G)
    {n : ℕ} (hn : 3 ≤ n) {p : ℝ → ℝ} (hp : Generated p)
    {D H : ℝ} (hd : 0 < D) (hh : 0 < H) :
    meridianIntegral a G (n+2) p D H =
      meridianIntegral a G n (step (n-2) p) D H := by
  have hq := hp.smooth 1
  have hq' : ContDiff ℝ 1 p := by simpa using hq
  have hr := angular_recurrence H (by omega : 0 < n-2) (hq'.differentiable one_ne_zero)
    hq'.continuous_deriv_one (h.cont (n+2) (by omega) D H hd hh) (h.radial n hn D H hd hh)
  have ha : ((n-2 : ℕ) : ℂ) * (a (n+2) : ℂ) = 2 * (π : ℂ) * a n := by
    exact_mod_cast h.area n hn
  have hpi : (2 : ℂ) * π ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
  unfold meridianIntegral
  rw [show n+2-3 = n-2+1 by omega,show n-3 = n-2-1 by omega]
  apply mul_left_cancel₀ hpi
  linear_combination (a (n+2) : ℂ) * hr +
    (H : ℂ) * angular H (n-2-1) (step (n-2) p) (G n D H) * ha

def Rate (a : ℕ → ℝ) (G : ℕ → ℝ → ℝ → ℝ → ℂ)
    (F : ℝ → ℂ) (lo hi : ℝ) (n : ℕ) (p : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ H : ℝ in atTop, ∀ D ∈ Set.Icc lo hi,
    ‖meridianIntegral a G n p D H - F D‖ ≤ C / √H

theorem DescentData.uniform_rate (h : DescentData a G) {F : ℝ → ℂ}
    {lo hi : ℝ} (hl : 0 < lo)
    (three : ∀ p, Generated p → Rate a G F lo hi 3 p)
    (four : ∀ p, Generated p → Rate a G F lo hi 4 p)
    (n : ℕ) (hn : 3 ≤ n) : Rate a G F lo hi n (fun _ => 1) := by
  refine descent (Rate a G F lo hi) three four ?_ n hn _ Generated.one
  intro j hj p hp hr
  obtain ⟨C,hC,hest⟩ := hr
  refine ⟨C,hC,?_⟩
  filter_upwards [hest,eventually_gt_atTop (0 : ℝ)] with H he hh
  intro D hD
  rw [h.lower hj hp (hl.trans_le hD.1) hh]
  exact he D hD

end Rotating

