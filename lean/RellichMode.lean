import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
noncomputable section
namespace Rotating.RellichMode
open Filter Topology Set
open scoped RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {u v : ℝ → E} {a q x : ℝ}

def energy (q : ℝ) (u v : ℝ → E) (x : ℝ) :=
  Real.exp (-|q|/x) * x * (‖u x‖^2 + ‖v x‖^2)

theorem deriv_energy (hx : 0 < x)
    (hu : HasDerivAt u (v x - (1/(2*x)) • u x) x)
    (hv : HasDerivAt v ((q/x^2 - 1) • u x - (1/(2*x)) • v x) x) :
    HasDerivAt (energy q u v)
      (Real.exp (-|q|/x) / x * (|q| * (‖u x‖^2 + ‖v x‖^2) + 2*q*⟪u x,v x⟫)) x := by
  have h := (((((hasDerivAt_const x (-|q|)).div (hasDerivAt_id' x) hx.ne').exp).mul
    (hasDerivAt_id' x))).mul (hu.norm_sq.add hv.norm_sq)
  apply h.congr_deriv
  simp only [Pi.add_apply,Pi.div_apply,Pi.mul_apply,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    real_inner_comm (u x) (v x)]
  field_simp
  ring

theorem positive (q : ℝ) (y z : E) :
    0 ≤ |q| * (‖y‖^2 + ‖z‖^2) + 2*q*⟪y,z⟫ := by
  have b : |2*q*⟪y,z⟫| ≤ |q| * (‖y‖^2 + ‖z‖^2) := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have h : 2 * |⟪y,z⟫| ≤ ‖y‖^2 + ‖z‖^2 := by
      nlinarith [abs_real_inner_le_norm y z, sq_nonneg (‖y‖ - ‖z‖)]
    linarith only [mul_le_mul_of_nonneg_left h (abs_nonneg q)]
  linarith only [(abs_le.mp b).1]

theorem zero (ha : 0 ≤ a)
    (hu : ∀ x > a, HasDerivAt u (v x - (1/(2*x)) • u x) x)
    (hv : ∀ x > a, HasDerivAt v ((q/x^2 - 1) • u x - (1/(2*x)) • v x) x)
    (hz : Tendsto (fun x => x * (‖u x‖^2 + ‖v x‖^2)) atTop (𝓝 0)) :
    ∀ x > a, u x = 0 ∧ v x = 0 := by
  have hd (t : ℝ) (ht : t ∈ Ioi a) := deriv_energy (ha.trans_lt ht) (hu t ht) (hv t ht)
  have hm : MonotoneOn (energy q u v) (Ioi a) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    intro t ht
    have ht' : t ∈ Ioi a := interior_subset ht
    rw [(hd t ht').deriv]
    exact mul_nonneg (div_nonneg (Real.exp_pos _).le (ha.trans ht'.le)) (positive _ _ _)
  have hlim : Tendsto (energy q u v) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := -|q|)).div_atTop tendsto_id
    unfold energy
    simpa only [id_eq,← mul_assoc,mul_zero] using (h.rexp.mul hz)
  intro t ht
  have hle : energy q u v t ≤ 0 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    filter_upwards [eventually_ge_atTop t] with y hy
    exact hm ht (ht.trans_le hy) hy
  have h : ‖u t‖^2 + ‖v t‖^2 ≤ 0 :=
    nonpos_of_mul_nonpos_right hle (mul_pos (Real.exp_pos _) (ha.trans_lt ht))
  constructor <;> apply norm_eq_zero.mp <;> nlinarith [sq_nonneg ‖u t‖,sq_nonneg ‖v t‖]

def adjusted (u v : ℝ → E) (x : ℝ) : E := v x + (1/(2*x)) • u x

theorem deriv_adjusted {m : ℝ} (hx : 0 < x) (hu : HasDerivAt u (v x) x)
    (hv : HasDerivAt v ((m^2/x^2 - 1) • u x - x⁻¹ • v x) x) :
    HasDerivAt (adjusted u v)
      (((m^2 - 1/4)/x^2 - 1) • u x - (1/(2*x)) • adjusted u v x) x := by
  have h := (hasDerivAt_const x (1:ℝ)).div ((hasDerivAt_id' x).const_mul 2)
    (by dsimp; positivity)
  apply (hv.add (h.smul hu)).congr_deriv
  unfold adjusted
  simp only [Pi.div_apply]
  module

theorem radial_zero {m : ℝ} (ha : 0 ≤ a)
    (hu : ∀ x > a, HasDerivAt u (v x) x)
    (hv : ∀ x > a, HasDerivAt v ((m^2/x^2 - 1) • u x - x⁻¹ • v x) x)
    (h₀ : Tendsto (fun x => Real.sqrt x • u x) atTop (𝓝 0))
    (h₁ : Tendsto (fun x => Real.sqrt x • v x) atTop (𝓝 0)) :
    ∀ x > a, u x = 0 ∧ v x = 0 := by
  have h₂ : Tendsto (fun x => Real.sqrt x • adjusted u v x) atTop (𝓝 0) := by
    have h : Tendsto (fun x : ℝ => 1/(2*x)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (1:ℝ))).div_atTop
        (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2))
    simpa only [adjusted,smul_add,smul_smul,mul_comm,zero_smul,add_zero]
      using h₁.add (h.smul h₀)
  have hlim : Tendsto (fun x => x * (‖u x‖^2 + ‖adjusted u v x‖^2)) atTop (𝓝 0) := by
    have h := (h₀.norm.pow 2).add (h₂.norm.pow 2)
    rw [norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with y hy
    simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
      mul_pow,Real.sq_sqrt hy,mul_add]
  intro x hx
  obtain ⟨h,h'⟩ := zero (q := m^2-1/4) (v := adjusted u v) ha
    (fun t ht => by simpa [adjusted] using hu t ht)
    (fun t ht => deriv_adjusted (ha.trans_lt ht) (hu t ht) (hv t ht)) hlim x hx
  exact ⟨h,by simpa [adjusted,h] using h'⟩

/-- Sommerfeld and zero leading coefficient for a single planar Fourier
mode force its vanishing throughout the exterior radial interval. -/
theorem outgoing_zero {m : ℤ} {f g : ℝ → ℂ} (ha : 0 ≤ a)
    (hu : ∀ x > a, HasDerivAt f (g x) x)
    (hv : ∀ x > a, HasDerivAt g ((((m : ℝ)^2/x^2 - 1) : ℝ) • f x - x⁻¹ • g x) x)
    (hfar : Tendsto (fun x => Real.sqrt x • f x) atTop (𝓝 0))
    (hout : Tendsto (fun x => Real.sqrt x • (g x - Complex.I * f x)) atTop (𝓝 0)) :
    ∀ x > a, f x = 0 ∧ g x = 0 := by
  apply radial_zero ha hu hv hfar
  have h := hout.add (hfar.const_mul Complex.I)
  simpa only [smul_sub,mul_smul_comm,mul_zero,sub_add_cancel,add_zero] using h

def flux (f g : ℝ → ℂ) (x : ℝ) := x * ⟪g x,Complex.I * f x⟫

theorem perp (z : ℂ) : ⟪z,Complex.I * z⟫ = 0 := by
  exact real_inner_I_smul_self ℂ z

structure Mode (a : ℝ) (m : ℤ) (f g : ℝ → ℂ) : Prop where
  first : ∀ x > a, HasDerivAt f (g x) x
  second : ∀ x > a, HasDerivAt g (((m : ℝ)^2/x^2 - 1) • f x - x⁻¹ • g x) x
  radiation : Tendsto (fun x => Real.sqrt x • (g x - Complex.I * f x)) atTop (𝓝 0)

variable {f g : ℝ → ℂ} {m : ℤ}
theorem Mode.conserved (h : Mode a m f g) (ha : 0 ≤ a) {x y : ℝ}
    (hx : a < x) (hy : a < y) : flux f g x = flux f g y := by
  have hd (r : ℝ) (hr : r ∈ Ioi a) : HasDerivAt (flux f g) 0 r := by
    have hp : 0 < r := ha.trans_lt hr
    have hv := (h.second r hr).inner ℝ ((h.first r hr).const_mul Complex.I)
    apply ((hasDerivAt_id' r).mul hv).congr_deriv
    simp only [inner_sub_left,real_inner_smul_left,perp]
    field_simp
    ring
  exact isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi a).isPreconnected
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).deriv) hx hy

theorem Mode.radiation_sq (h : Mode a m f g) :
    Tendsto (fun x => x * (‖g x‖^2 + ‖f x‖^2) - 2 * flux f g x) atTop (𝓝 0) := by
  have ht := h.radiation.norm.pow 2
  rw [norm_zero,zero_pow (by decide : 2 ≠ 0)] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,
    Real.sq_sqrt hr,norm_sub_sq_real,norm_mul,Complex.norm_I,one_mul,flux]
  ring

theorem Mode.nonnegative (h : Mode a m f g) (ha : 0 ≤ a) (hx : a < x) :
    0 ≤ flux f g x := by
  have ht : Tendsto (fun y => y * (‖g y‖^2 + ‖f y‖^2)) atTop (𝓝 (2 * flux f g x)) := by
    have h' := h.radiation_sq.add_const (2 * flux f g x)
    rw [zero_add] at h'
    apply h'.congr'
    filter_upwards [eventually_gt_atTop a] with y hy
    rw [h.conserved ha hy hx,sub_add_cancel]
  have hp : 0 ≤ 2 * flux f g x := le_of_tendsto_of_tendsto tendsto_const_nhds ht (by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
    positivity)
  linarith

/-- Zero net flux on one circle and modewise Sommerfeld suffice. No
far-field expansion or uniform summation of the asymptotics is used. -/
theorem flux_zero {F G : ℤ → ℝ → ℂ} (ha : 0 ≤ a)
    (h : ∀ j, Mode a j (F j) (G j)) (hx : a < x)
    (hs : HasSum (fun j => flux (F j) (G j) x) 0) :
    ∀ j, ∀ y > a, F j y = 0 ∧ G j y = 0 := by
  intro j
  have hpos := fun i => (h i).nonnegative ha hx
  have hz : flux (F j) (G j) x = 0 := by
    apply le_antisymm _ (hpos j)
    have hb := hs.summable.le_tsum j (fun i _ => hpos i)
    rw [hs.tsum_eq] at hb
    exact hb
  apply outgoing_zero ha (h j).first (h j).second _ (h j).radiation
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hlim := (h j).radiation.norm
  rw [norm_zero] at hlim
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hlim
  filter_upwards [eventually_gt_atTop a] with y hy
  rw [norm_smul,norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have hy' := ((h j).conserved ha hy hx).trans hz
  have hperp := (mul_eq_zero.mp hy').resolve_left (ha.trans_lt hy).ne'
  rw [norm_sub_sq_real,norm_mul,Complex.norm_I,one_mul,hperp]
  nlinarith [sq_nonneg ‖G j y‖]

end Rotating.RellichMode
#print axioms Rotating.RellichMode.flux_zero
#print axioms Rotating.RellichMode.outgoing_zero
#print axioms Rotating.RellichMode.radial_zero
#print axioms Rotating.RellichMode.zero
