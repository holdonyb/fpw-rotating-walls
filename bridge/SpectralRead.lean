import WarpIdentify
noncomputable section
namespace Rotating.Shape.Spectral
open Set Filter Topology Metric FPW FPW.ModeBanach FPW.CenterParameters FPW.StripPacked
open Energy Energy.Meridian Energy.PlaneTransfer
open scoped Real ComplexConjugate
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 85000
set_option synthInstance.maxSize 4096

abbrev Band := StripPacked T
theorem h5 : 1 ≤ 5 := by decide

def value (U : Band) (x θ : ℝ) := ∑' n : ℤ, raw 5 U n x * wallPhase θ ^ n

variable {x : ℝ}
theorem value_sum (U : Band) (hx : x ∈ Icc 0 T) (θ : ℝ) :
    HasSum (fun n : ℤ => raw 5 U n x * wallPhase θ ^ n) (value U x θ) := by
  apply Summable.hasSum
  apply Summable.of_norm
  have h : ‖wallPhase θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  simpa only [norm_mul,norm_zpow,h,one_zpow,mul_one] using! summable_raw hT h5 U hx

theorem value_add (U V : Band) (hx : x ∈ Icc 0 T) (θ : ℝ) :
    value (U+V) x θ = value U x θ + value V x θ := by
  apply (value_sum _ hx θ).unique
  exact ((value_sum U hx θ).add (value_sum V hx θ)).congr_fun
    (fun n => by rw [raw_add,add_mul])

theorem value_mul (U V : Band) (hx : x ∈ Icc 0 T) (θ : ℝ) :
    value (mulReal hT h5 U V) x θ = value U x θ * value V x θ := by
  apply (value_sum _ hx θ).unique
  apply (WarpCylinder.fourier_product (value_sum U hx θ) (value_sum V hx θ)).congr_fun
  intro n
  change raw 5 (product hT h5 U V) n x * _ = _
  rw [raw_product _ _ _ _ _ hx];rfl

theorem value_smul (r : ℂ) (U : Band) (x θ : ℝ) :
    value (r • U) x θ = r * value U x θ := by
  simp only [value,raw_smul,mul_assoc,tsum_mul_left]

theorem value_real (r : ℝ) (U : Band) (x θ : ℝ) :
    value (r • U) x θ = (r:ℂ) * value U x θ := by
  simp only [value,raw_real_smul,Complex.real_smul,mul_assoc,tsum_mul_left]

theorem value_neg (U : Band) (x θ : ℝ) : value (-U) x θ = - value U x θ := by
  rw [← neg_one_smul ℂ U,value_smul,neg_one_mul]

theorem value_sub (U V : Band) (hx : x ∈ Icc 0 T) (θ : ℝ) :
    value (U-V) x θ = value U x θ - value V x θ := by
  rw [sub_eq_add_neg,value_add _ _ hx,value_neg,sub_eq_add_neg]

theorem value_conj (U : Band) (hx : x ∈ Icc 0 T) (θ : ℝ) :
    value (conjugateColumn hT 5 U) x θ = conj (value U x θ) := by
  apply (value_sum _ hx θ).unique
  exact (WarpCylinder.fourier_conj (value_sum U hx θ)).congr_fun
    (fun n => by rw [raw_conjugateColumn _ _ _ _ hx];rfl)

theorem value_one (hx : x ∈ Icc 0 T) (θ : ℝ) : value (unitMode T) x θ = 1 := by
  apply (value_sum _ hx θ).unique
  exact (hasSum_ite_eq (0:ℤ) (1:ℂ)).congr_fun
    (fun n => by rw [raw_unitMode _ _ hx];split <;> simp_all)

def component (i : Fin 2) (U : Band) : Band :=
  if i = 0 then (2:ℂ)⁻¹ • (U + conjugateColumn hT 5 U)
  else ((2:ℂ)*Complex.I)⁻¹ • (U - conjugateColumn hT 5 U)

theorem comp_value (i : Fin 2) (U : Band) (hx : x ∈ Icc 0 T) (θ : ℝ) :
    value (component i U) x θ = (E (value U x θ) i : ℂ) := by
  rw [component,E_xy]
  fin_cases i
  · change value (if (0:Fin 2) = 0 then _ else _) _ _ = (xy _ _ 0 : ℂ)
    rw [if_pos rfl,value_smul,value_add _ _ hx,value_conj _ hx]
    rw [Energy.Meridian.left,Complex.add_conj];push_cast;ring
  · change value (if (1:Fin 2) = 0 then _ else _) _ _ = (xy _ _ 1 : ℂ)
    rw [if_neg one_ne_zero,value_smul,value_sub _ _ hx,value_conj _ hx,
      Energy.Meridian.right,Complex.sub_conj]
    field_simp;push_cast;rfl

theorem comp_analytic (i : Fin 2) (U : Band) : AnalyticAt ℝ (component i) U := by
  have hc := (conjugateColumn hT 5).analyticAt U
  unfold component
  by_cases e : i = 0
  · simp only [if_pos e]
    exact (analyticAt_const (v := (2:ℂ)⁻¹)).smul (analyticAt_id.add hc)
  simp only [if_neg e]
  exact (analyticAt_const (v := ((2:ℂ)*Complex.I)⁻¹)).smul (analyticAt_id.sub hc)

end Rotating.Shape.Spectral
#print axioms Rotating.Shape.Spectral.comp_value
#print axioms Rotating.Shape.Spectral.comp_analytic
#print axioms Rotating.Shape.Spectral.value_mul
