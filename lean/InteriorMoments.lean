import InteriorOrder
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
noncomputable section
namespace Rotating.Energy.Interior
open Set Filter Topology MeasureTheory TemperedDistribution FourierTransform
open scoped SchwartzMap Real Laplacian LineDeriv
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096
abbrev One := Lp ℂ 1 (volume : Measure Plane)

theorem identify {f g : Wave 2} (hf : LocallyIntegrable f) (hg : LocallyIntegrable g)
    (he : ∀ a : Smooth, (∫ x, a x * f x) = ∫ x, a x * g x) :
    f =ᵐ[volume] g := by
  apply ae_eq_of_integral_contDiff_smul_eq hf hg
  intro b hb hs
  have h : HasCompactSupport (Complex.ofRealCLM ∘ b) := hs.comp_left (map_zero _)
  let a : Smooth := h.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hb)
  simp_rw [Complex.real_smul]
  exact he a

theorem product_local {f g : Wave 2} (hf : Continuous f) (hg : LocallyIntegrable g) :
    LocallyIntegrable (fun x => f x * g x) := by
  rw [locallyIntegrable_iff]
  intro K hk
  exact IntegrableOn.continuousOn_mul hf.continuousOn (hg.integrableOn_isCompact hk) hk

theorem weighted (u v : One) {g : Wave 2} (hg : Function.HasTemperateGrowth g)
    (h : (v : DistField) = smulLeftCLM ℂ g (u : DistField)) :
    Integrable (fun x => g x * u x) := by
  have hv := L1.integrable_coeFn v
  refine hv.congr (identify hv.locallyIntegrable (product_local hg.1.continuous
    (L1.integrable_coeFn u).locallyIntegrable) ?_)
  intro a
  have he := congrArg (fun t : DistField => t a) h
  simpa only [Lp.toTemperedDistribution_apply,smulLeftCLM_apply_apply,
    SchwartzMap.smulLeftCLM_apply_apply hg,smul_eq_mul,mul_assoc,mul_left_comm] using he

theorem moments (u : DistField) (hu : ∀ s, MemSobolev s 2 u)
    (v : One) (hv : 𝓕 u = (v : DistField)) (n : ℕ) :
    Integrable (fun x => ‖x‖ ^ n * ‖v x‖) := by
  have h : MemSobolev 2 2 (besselPotential Plane ℂ (2*n) u) :=
    memSobolev_besselPotential_iff.mpr (hu _)
  obtain ⟨w,hw⟩ := h.fourier_memL1 (by norm_num [Plane,Point])
  rw [fourier_besselPotential_eq_smulLeftCLM_fourier_apply,hv] at hw
  have hi := (weighted v w (by fun_prop) hw.symm).norm
  apply hi.mono' (by fun_prop)
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),
    norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
    Real.rpow_natCast,abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
    (by nlinarith [sq_nonneg (‖x‖-1)] : ‖x‖ ≤ 1+‖x‖^2) n) (norm_nonneg _)

end Rotating.Energy.Interior
#print axioms Rotating.Energy.Interior.moments
