import Exterior.Free

noncomputable section
namespace Rotating
open Real Filter Topology FPW

def poleValue (n : ℕ) (r : ℝ) := (angularArea (n+2) : ℂ) * (r : ℂ)^(n-1) * green n r
def poleSlope (n : ℕ) (r : ℝ) := (angularArea (n+2) : ℂ) * (r : ℂ)^(n-1) * greenD n r

def UnitPole (n : ℕ) :=
  Tendsto (poleValue n) (𝓝[>] 0) (𝓝 0) ∧ Tendsto (poleSlope n) (𝓝[>] 0) (𝓝 (-1))

theorem hankel_vanish : Tendsto (fun r : ℝ => (r:ℂ)*hankel0 r) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun r : ℝ => √r * ‖hankelGamma‖) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_sqrt.continuousWithinAt (s := Set.Ioi 0)
      (x := 0)).tendsto.mul_const ‖hankelGamma‖
  apply squeeze_zero_norm' _ h
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : 0 < r := hr
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr']
  apply (mul_le_mul_of_nonneg_left (hankel0_bound hr') hr'.le).trans
  exact le_of_eq (by field_simp;rw [sq_sqrt hr'.le,mul_comm])

theorem hankel_slope : Tendsto (fun r : ℝ => (r:ℂ)*hankel0D r) (𝓝[>] 0) (𝓝 1) := by
  have h0 : Tendsto (fun r : ℝ => (besselJ0 r : ℂ)) (𝓝[>] 0) (𝓝 1) := by
    simpa [besselJ0_zero] using! (Complex.continuous_ofReal.comp continuous_besselJ0).continuousWithinAt
      (s := Set.Ioi 0) (x := 0) |>.tendsto
  have h1 : Tendsto (fun r : ℝ => (besselJ1 r : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa [besselJ1_zero] using! (Complex.continuous_ofReal.comp continuous_besselJ1).continuousWithinAt
      (s := Set.Ioi 0) (x := 0) |>.tendsto
  have h := ((tendsto_const_nhds (x := (1:ℂ))).sub (h1.mul hankel_vanish)).div h0 one_ne_zero
  simp only [mul_zero,sub_zero,div_one] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin,h0.eventually_ne one_ne_zero] with r hr hne
  apply (div_eq_iff hne).mpr
  linear_combination -(hankel0_wronskian (show 0 < r from hr))

theorem pole_two : UnitPole 2 := by
  have hc : (2:ℂ)*π*stepC = -1 := by
    unfold stepC
    have := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    field_simp
  constructor
  · have h := hankel_vanish.neg
    rw [neg_zero] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    change -((r:ℂ)*hankel0 r) = (↑(2*π:ℝ):ℂ) * (r:ℂ)^1 * cyl stepC r
    rw [cyl,abs_of_pos (show 0 < r from hr)]
    push_cast
    linear_combination -(r:ℂ) * hankel0 r * hc
  · apply hankel_slope.neg.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    change -((r:ℂ)*hankel0D r) = (↑(2*π:ℝ):ℂ) * (r:ℂ)^1 * cylD stepC r
    rw [cylD,abs_of_pos (show 0 < r from hr)]
    push_cast
    linear_combination -(r:ℂ) * hankel0D r * hc

theorem pole_three : UnitPole 3 := by
  have h0 : Tendsto (fun r : ℝ => (r:ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
  have hc : Tendsto cisR (𝓝[>] 0) (𝓝 1) := by
    simpa [cisR] using! (h0.const_mul Complex.I).cexp
  have hp := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  let c := 1/(4*(π:ℂ))
  have hv : Tendsto (poleValue 3) (𝓝[>] 0) (𝓝 0) := by
    have h := h0.mul hc
    rw [zero_mul] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    have := Complex.ofReal_ne_zero.mpr (show 0 < r from hr).ne'
    change (r:ℂ) * cisR r = (angularArea 5:ℂ) * (r:ℂ)^2 * spherical c r
    norm_num [angularArea,spherical,cisR,c]
    field_simp
    norm_num
  refine ⟨hv,?_⟩
  have h := (hv.const_mul Complex.I).sub hc
  rw [mul_zero,zero_sub] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have := Complex.ofReal_ne_zero.mpr (show 0 < r from hr).ne'
  change Complex.I * ((angularArea 5:ℂ)*(r:ℂ)^2*spherical c r) - cisR r =
      (angularArea 5:ℂ)*(r:ℂ)^2*sphereD c r
  norm_num [angularArea,sphereD,spherical,cisR,c]
  field_simp
  ring


theorem UnitPole.next {n : ℕ} (hn : 2 ≤ n) (h : UnitPole n) : UnitPole (n+2) := by
  have ha : (n:ℂ) * angularArea (n+4) = 2 * (π:ℂ) * angularArea (n+2) := by
    have hx := green_data.area (n+2) (by omega)
    rw [show n+2-2 = n by omega] at hx
    exact_mod_cast hx
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hp := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  have heq : (angularArea (n+4):ℂ) * stepC = - (angularArea (n+2):ℂ)/n := by
    unfold stepC
    field_simp
    linear_combination -ha
  have hg (r : ℝ) : green (n+2) r = stepC * greenD n r / r := by
    match n with
    | 0 | 1 => omega
    | _+2 => rfl
  have hd (r : ℝ) : greenD (n+2) r = stepC * (-green n r - n * greenD n r / r) / r := by
    match n with
    | 0 | 1 => omega
    | _+2 => rfl
  have ht : Tendsto (fun r : ℝ => (r:ℂ)/n) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((Complex.continuous_ofReal.continuousWithinAt
      (s := Set.Ioi 0) (x := 0)).tendsto.div_const (n:ℂ))
  have hpow (r : ℝ) : (r:ℂ)^(n+2-1) = (r:ℂ)^(n-1) * (r:ℂ)^2 := by
    rw [← pow_add,show n-1+2=n+2-1 by omega]
  constructor
  · have h0 := ht.neg.mul h.2
    rw [neg_zero,zero_mul] at h0
    apply h0.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' := Complex.ofReal_ne_zero.mpr (show 0 < r from hr).ne'
    dsimp only [poleValue,poleSlope]
    rw [hg,hpow]
    rw [show ∀ a b c d e : ℂ, a*b*(c*d/e) = a*c*(b*d/e) by intros; ring,heq]
    field_simp
  · have h0 := h.2.add (ht.mul h.1)
    rw [zero_mul,add_zero] at h0
    apply h0.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' := Complex.ofReal_ne_zero.mpr (show 0 < r from hr).ne'
    dsimp only [poleValue,poleSlope]
    rw [hd,hpow]
    rw [show ∀ a b c d e : ℂ, a*b*(c*d/e) = a*c*(b*d/e) by intros; ring,heq]
    field_simp
    ring

theorem green_unit_pole (n : ℕ) (hn : 2 ≤ n) : UnitPole n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 => omega
    | 2 => exact pole_two
    | 3 => exact pole_three
    | j+4 => exact (ih (j+2) (by omega) (by omega)).next (by omega)

end Rotating
