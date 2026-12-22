import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The radial conjugation at positive radius. The factor R^(-m) is a
constant of differentiation. The proof works for any real m, including
the half-integral powers needed in odd dimension. -/
noncomputable section
namespace Rotating
open Filter Topology

def weighted (m : ℝ) (f : ℝ → ℂ) (r : ℝ) : ℂ := (r ^ m : ℝ) * f r

theorem weighted_first {f : ℝ → ℂ} {r : ℝ} (m : ℝ)
    (hr : 0 < r) (h : DifferentiableAt ℝ f r) :
    HasDerivAt (weighted m f)
      ((m : ℂ) * (↑(r ^ (m-1) : ℝ) : ℂ) * f r + (↑(r ^ m : ℝ) : ℂ) * deriv f r) r := by
  have hrp := (Real.hasDerivAt_rpow_const (p := m) (Or.inl hr.ne')).ofReal_comp
  simpa only [weighted, Complex.ofReal_mul] using! hrp.fun_mul h.hasDerivAt

theorem conjugate_radial {f : ℝ → ℂ} {r : ℝ} (m : ℝ) (hr : 0 < r)
    (h : ∀ᶠ t in 𝓝 r, DifferentiableAt ℝ f t)
    (hd : DifferentiableAt ℝ (deriv f) r) :
    -deriv (deriv (weighted m f)) r +
        ((m : ℂ) * (m - 1) / (r : ℂ)^2) * weighted m f r =
      (↑(r ^ m : ℝ) : ℂ) * (-deriv (deriv f) r - (2 * (m : ℂ) / r) * deriv f r) := by
  have he : deriv (weighted m f) =ᶠ[𝓝 r]
      (fun t : ℝ => (m : ℂ) * (↑(t ^ (m-1) : ℝ) : ℂ) * f t +
        (↑(t ^ m : ℝ) : ℂ) * deriv f t) := by
    filter_upwards [h, lt_mem_nhds hr] with t ht ht'
    exact (weighted_first m ht' ht).deriv
  have h₁ := ((Real.hasDerivAt_rpow_const (p := m-1) (Or.inl hr.ne')).ofReal_comp.const_mul
    (m : ℂ)).fun_mul h.self_of_nhds.hasDerivAt
  have h₂ := (Real.hasDerivAt_rpow_const (p := m) (Or.inl hr.ne')).ofReal_comp.fun_mul hd.hasDerivAt
  rw [he.deriv_eq, (h₁.fun_add h₂).deriv]
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  simp only [weighted, Real.rpow_sub_one hr.ne', Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one]
  field_simp
  ring

theorem potential_factor (n : ℕ) :
    ((n : ℝ)-2)/2 * (((n : ℝ)-2)/2 - 1) = ((n : ℝ)-2)*(n-4)/4 := by ring

end Rotating

