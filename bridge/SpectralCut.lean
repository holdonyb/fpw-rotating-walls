import SpectralPotential
import SpectralEnd
noncomputable section
namespace Rotating.Shape.Spectral
open Set Filter Topology Metric FPW FPW.ModeBanach FPW.CenterParameters FPW.StripPacked
open Energy Energy.Meridian Energy.PlaneTransfer
open scoped Real ComplexConjugate
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 85000
set_option synthInstance.maxSize 4096

variable {K : ℕ} {μ : ℝ} {g : Space} {z : Control}

def Radius (K : ℕ) (g : Space) := ∀ᶠ C in 𝓝 (planar g), StripPacked.Admissible hT h5 K C
def Ready (K : ℕ) (μ : ℝ) (z : Control) :=
  IsUnit (den z) ∧ StripPacked.Admissible hT h5 K (corrected μ z)

theorem cutoff : ∃ K, ∀ᶠ g in 𝓝 (0:Space), Radius K g := by
  let c := fun x : ℝ => a^2 * Real.exp (2*x)
  have hb : ∀ x ∈ Icc 0 T, |c x| ≤ a^2 * Real.exp (2*T) := by
    intro x hx
    rw [abs_of_nonneg (show 0 ≤ c x by unfold c; positivity)]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2 (by norm_num))) (sq_nonneg _)
  have hraw (n) (x) (hx : x ∈ Icc 0 T) :
      raw 5 (planar 0) n x = if n = 0 then (c x : ℂ) else 0 := by
    rw [planar,WallSolution.potential,map_zero]
    exact raw_potential_zero hT h5 a n hx
  obtain ⟨K,r,hr,hb'⟩ := radial_neighborhood hT h5 (planar 0)
    (c := c) (by unfold c;fun_prop) hb hraw
  refine ⟨K,?_⟩
  filter_upwards [(planar_an 0).continuousAt.eventually (ball_mem_nhds (planar 0) hr)] with g hg
  exact (isOpen_ball.eventually_mem hg).mono (fun C h => hb' C h)

theorem Radius.near (h : Radius K g) (μ : ℝ) :
    ∀ᶠ z in 𝓝 (((g,0),0) : Control), Ready K μ z := by
  have hv := corrected_an μ (g,0)
  have hh : Tendsto (corrected μ) (𝓝 ((g,0),0)) (𝓝 (planar g)) := by
    simpa only [corrected_base] using hv.continuousAt.tendsto
  exact (divided (g,0)).and (hh.eventually h)

theorem Ready.potential (h : Ready K μ z) (x : ℝ) (hx : x ∈ Icc 0 T) :
    let V := (mainSurface z.1.1 z.1.2).coeff μ z.2;
    Continuous (V x) ∧ Function.Periodic (V x) (2*π) ∧ ∀ t, conj (V x t) = V x t := by
  intro V
  have he : value (corrected μ z) x = V x := funext (corrected_value μ h.1 hx)
  refine ⟨he ▸ cont_value _ hx,he ▸ period_value _ _,?_⟩
  intro t
  simp [V,Surface.coeff,zeroth]

theorem Ready.mean (h : Ready K μ z) (x : ℝ) (hx : x ∈ Icc 0 T) (j : ℤ) :
    raw 5 (corrected μ z) j x = Circle.mean j ((mainSurface z.1.1 z.1.2).coeff μ z.2 x) := by
  rw [← mean_value _ hx,funext (corrected_value μ h.1 hx)]

end Rotating.Shape.Spectral
#print axioms Rotating.Shape.Spectral.cutoff
#print axioms Rotating.Shape.Spectral.Radius.near
#print axioms Rotating.Shape.Spectral.Ready.mean
