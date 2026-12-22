import EnergyIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

noncomputable section
namespace Rotating.Energy
open MeasureTheory Pull Filter Topology Weak
open scoped ENNReal RealInnerProductSpace
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

theorem ess (a : Coef) : ∀ᵐ x, |a x| ≤ ‖a‖ := by
  rw [Lp.norm_def,toReal_eLpNorm (Lp.memLp a).1]
  simpa only [Real.norm_eq_abs] using ae_le_lpNorm_exponent_top (Lp.memLp a)

def detAt (D : MatrixField) (x : Plane) :=
  jac (1 + D 0 0 x) (D 0 1 x) (D 1 0 x) (1 + D 1 1 x)

def detOp (D : MatrixField) :=
  jac (1 + multiply (D 0 0)) (multiply (D 0 1)) (multiply (D 1 0)) (1 + multiply (D 1 1))

theorem det_pos {D : MatrixField} (h : ∀ i j, ‖D i j‖ < 1/4) :
    ∀ᵐ x, 0 < detAt D x := by
  have aux (i j : Fin 2) : ∀ᵐ x, |D i j x| < 1/4 :=
    (ess _).mono fun _ ha => lt_of_le_of_lt ha (h i j)
  filter_upwards [aux 0 0,aux 0 1,aux 1 0,aux 1 1] with x ha hb hc hd
  have he := mul_lt_mul_of_pos_left (show 3/4 < 1 + D 1 1 x by linarith [(abs_lt.mp hd).1])
    (show 0 < 1 + D 0 0 x by linarith [(abs_lt.mp ha).1])
  have hf : D 0 1 x * D 1 0 x ≤ 1/4*(1/4) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul hb.le hc.le (abs_nonneg _) (by norm_num)
  unfold detAt jac
  linarith [(abs_lt.mp ha).1]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}
  {D : X → MatrixField} {y : X → Coef} {t : X → ℝ}

theorem good (hD : ∀ i j, AnalyticAt ℝ (fun z => D z i j) x)
    (hy : AnalyticAt ℝ y x) (ht : AnalyticAt ℝ t x)
    (e : D x = 0) (h : t x = 0) :
    ∀ᶠ z in 𝓝 x, (∀ᵐ u, 0 < detAt (D z) u) ∧
      (∀ᵐ u, 0 < 1 + t z * y z u) ∧ IsUnit (detOp (D z)) ∧ IsUnit (1 + t z • multiply (y z)) := by
  have small (i j : Fin 2) : ∀ᶠ z in 𝓝 x, ‖D z i j‖ < 1/4 :=
    (hD i j).continuousAt.norm.eventually (gt_mem_nhds (by simp [e]))
  have hd : ∀ᶠ z in 𝓝 x, ∀ i j, ‖D z i j‖ < 1/4 :=
    eventually_all.mpr fun i => eventually_all.mpr (small i)
  have ht' : ∀ᶠ z in 𝓝 x, |t z| * ‖y z‖ < 1 :=
    (ht.continuousAt.abs.mul hy.continuousAt.norm).eventually (gt_mem_nhds (by simp [h]))
  have hc (i j : Fin 2) : ContinuousAt (fun z => multiply (D z i j)) x :=
    multiply.continuous.continuousAt.comp (hD i j).continuousAt
  have hd' : ContinuousAt (fun z => detOp (D z)) x :=
    ((continuousAt_const.add (hc 0 0)).mul (continuousAt_const.add (hc 1 1))).sub
      ((hc 0 1).mul (hc 1 0))
  have hv : ContinuousAt (fun z => 1 + t z • multiply (y z)) x :=
    continuousAt_const.add (ht.continuousAt.smul (multiply.continuous.continuousAt.comp hy.continuousAt))
  have h1 := hd'.eventually (Units.isOpen.eventually_mem (by simp [detOp,jac,e]))
  have h2 := hv.eventually (Units.isOpen.eventually_mem (by simp [h]))
  filter_upwards [hd,ht',h1,h2] with z hz ht0 hu hv'
  refine ⟨det_pos hz,?_,hu,hv'⟩
  filter_upwards [ess (y z)] with u hu'
  have H : |t z * y z u| < 1 := by
    rw [abs_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hu' (abs_nonneg _)) ht0
  linarith [(abs_lt.mp H).1]

/-- Pointwise principal part and the mass coefficient for the rotated
meridian problem, including the Jacobian on the mass term. -/
def metricAt (D : MatrixField) (i j : Fin 2) (u : Plane) :=
  Pull.principal (1 + D 0 0 u) (D 0 1 u) (D 1 0 u) (1 + D 1 1 u) i j

def massAt (D : MatrixField) (γ t : ℝ) (y β : Coef) (u : Plane) :=
  detAt D u * (γ*t*t*(β u*(1+t*y u)⁻¹*(1+t*y u)⁻¹)-1)

theorem pull_integral {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (ι : V →L[ℝ] Bundle) (γ : ℝ) (β : Coef)
    (hD : ∀ i j, AnalyticAt ℝ (fun z => D z i j) x)
    (hy : AnalyticAt ℝ y x) (ht : AnalyticAt ℝ t x)
    (e : D x = 0) (h : t x = 0) :
    ∀ᶠ z in 𝓝 x, ∀ (u : Bundle) (v : V),
      form ι (principalPart (D z)) (volumePart (D z) γ (t z) (y z) β) u v =
      (∑ i, ∑ j, ∫ p, ⟪metricAt (D z) i j p • u (some j) p,ι v (some i) p⟫) +
      ∫ p, ⟪massAt (D z) γ (t z) (y z) β p • u none p,ι v none p⟫ := by
  filter_upwards [good (D := D) hD hy ht e h] with z hz
  obtain ⟨hdet,hpos,hunit,hunit'⟩ := hz
  have ha := identity_action.add (scalar_action (D z 0 0))
  have hd := identity_action.add (scalar_action (D z 1 1))
  have hb := scalar_action (D z 0 1)
  have hc := scalar_action (D z 1 0)
  exact integral_form ι _ _ _ _ (principal_acts ha hb hc hd hunit
    (hdet.mono fun _ hh => hh.ne')) ((jac_acts ha hb hc hd).mul
      (potential_acts (scalar_action (y z)) (scalar_action β) γ (t z) hunit'
        (hpos.mono fun _ hh => hh.ne')))

end Rotating.Energy
#print axioms Rotating.Energy.good
#print axioms Rotating.Energy.pull_integral
