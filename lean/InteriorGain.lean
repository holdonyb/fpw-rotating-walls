import PullSquare
import Mathlib.Analysis.Distribution.Sobolev
noncomputable section
namespace Rotating.Energy.Interior
open Set Filter Topology MeasureTheory TemperedDistribution FourierTransform
open scoped SchwartzMap Real Laplacian LineDeriv
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096
abbrev DistField := 𝓢'(Plane,ℂ)

theorem bessel_two (u : DistField) :
    besselPotential Plane ℂ 2 u = u + Complex.ofReal ((-(2 * π) ^ 2 : ℝ)⁻¹) • (Δ u) := by
  let g := fun x : Plane => Complex.ofReal (‖x‖ ^ 2)
  have h : (fun x : Plane => Complex.ofReal ((1 + ‖x‖ ^ 2) ^ ((2:ℝ) / 2))) =
      (fun _ : Plane => (1:ℂ)) + g := by
    ext x
    simp [g]
  have he : fourierMultiplierCLM ℂ ((fun _ : Plane => (1:ℂ)) + g) u =
      u + fourierMultiplierCLM ℂ g u := by
    rw [fourierMultiplierCLM_apply,smulLeftCLM_add (g₁ := fun _ : Plane => (1:ℂ)) (g₂ := g) (by fun_prop) (by unfold g; fun_prop),
      _root_.add_apply,smulLeftCLM_const,one_smul,
      FourierTransform.fourierInv_add,FourierTransform.fourierInv_fourier_eq]
    rfl
  rw [besselPotential,h,he,laplacian_eq_fourierMultiplierCLM]
  have hn : -(2 * π) ^ 2 ≠ 0 := neg_ne_zero.mpr (by positivity)
  rw [Complex.coe_smul,inv_smul_smul₀ hn]

theorem gain {s : ℝ} {u : DistField} (hu : MemSobolev s 2 u)
    (hΔ : MemSobolev (s-1) 2 (Δ u)) : MemSobolev (s+1) 2 u := by
  rw [show s+1 = 2 + (s-1) by ring,← memSobolev_besselPotential_iff,bessel_two]
  exact (hu.mono (by linarith)).add (hΔ.smul _)

end Rotating.Energy.Interior
#print axioms Rotating.Energy.Interior.gain
