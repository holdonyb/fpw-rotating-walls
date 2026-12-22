import ShellPair
import WeakInverse

noncomputable section
namespace Rotating.Weak
open MeasureTheory Shell
open scoped ComplexConjugate
variable {Y E : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
  [OpensMeasurableSpace Y] {μ : Measure Y} [NormedAddCommGroup E] [NormedSpace ℝ E]

def times (g : C(Y,ℂ)) (f : Lp ℂ 1 μ) : Lp ℂ 1 μ :=
  (product_integrable f g).toL1 _

theorem times_ae (g : C(Y,ℂ)) (f : Lp ℂ 1 μ) :
    ⇑(times g f) =ᵐ[μ] fun y => g y * f y := (product_integrable f g).coeFn_toL1

def mult (μ : Measure Y) (g : C(Y,ℂ)) : Lp ℂ 1 μ →L[ℝ] Lp ℂ 1 μ := by
  let L : Lp ℂ 1 μ →ₗ[ℝ] Lp ℂ 1 μ := {
    toFun := times g
    map_add' := by
      intro f h
      apply Lp.ext
      filter_upwards [times_ae g (f+h),Lp.coeFn_add f h,Lp.coeFn_add (times g f) (times g h),
        times_ae g f,times_ae g h] with y h1 h2 h3 h4 h5
      rw [h1,h2,h3,Pi.add_apply,Pi.add_apply,h4,h5,mul_add]
    map_smul' := by
      intro c f
      apply Lp.ext
      filter_upwards [times_ae g (c • f),Lp.coeFn_smul c f,Lp.coeFn_smul c (times g f),
        times_ae g f] with y h1 h2 h3 h4
      change times g (c • f) y = (c • times g f) y
      rw [h1,h2,h3,Pi.smul_apply,Pi.smul_apply,h4]
      simp [Complex.real_smul,mul_left_comm] }
  apply L.mkContinuous ‖g‖
  intro f
  rw [L1.norm_eq_integral_norm,L1.norm_eq_integral_norm f,← integral_const_mul]
  apply integral_mono_ae (L1.integrable_coeFn _).norm ((L1.integrable_coeFn f).norm.const_mul _)
  filter_upwards [times_ae g f] with y h
  change ‖times g f y‖ ≤ _
  rw [h,norm_mul]
  exact mul_le_mul_of_nonneg_right (g.norm_coe_le_norm y) (norm_nonneg _)

/-- Three measured fields on the annulus, in the order value, x, y.
For real weak pairings take the conjugated test fields here. -/
structure LocalData (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure Y) where
  val : E →L[ℝ] Lp ℂ 1 μ
  dx : E →L[ℝ] Lp ℂ 1 μ
  dy : E →L[ℝ] Lp ℂ 1 μ

/-- The coefficients are Δχ, 2∂₁χ and 2∂₂χ, respectively. -/
structure Coeff (Y : Type*) [TopologicalSpace Y] where
  lap : C(Y,ℂ)
  x : C(Y,ℂ)
  y : C(Y,ℂ)

def comm (c : Coeff Y) (t : LocalData E μ) : E →L[ℝ] Lp ℂ 1 μ :=
  -((mult μ c.lap).comp t.val + (mult μ c.x).comp t.dx + (mult μ c.y).comp t.dy)

theorem comm_ae (c : Coeff Y) (t : LocalData E μ) (u : E) :
    ⇑(comm c t u) =ᵐ[μ] fun y =>
      -(c.lap y * t.val u y + c.x y * t.dx u y + c.y y * t.dy u y) := by
  let a := times c.lap (t.val u)
  let b := times c.x (t.dx u)
  let d := times c.y (t.dy u)
  change ⇑(-(a+b+d)) =ᵐ[μ] _
  filter_upwards [Lp.coeFn_neg (a+b+d),Lp.coeFn_add (a+b) d,Lp.coeFn_add a b,
    times_ae c.lap (t.val u),times_ae c.x (t.dx u),times_ae c.y (t.dy u)] with y h1 h2 h3 h4 h5 h6
  rw [h1,Pi.neg_apply,h2,Pi.add_apply,h3,Pi.add_apply]
  unfold a b d
  rw [h4,h5,h6]

def weakSource (c : Coeff Y) (t : LocalData E μ) : C(Y,ℂ) →L[ℝ] Dual E :=
  ((ContinuousLinearMap.compL ℝ E ℂ ℝ Complex.reCLM).comp
    (((pairing μ).comp (comm c t)).flip))

theorem weak_action (c : Coeff Y) (t : LocalData E μ) (v : C(Y,ℂ)) (η : E) :
    weakSource c t v η =
    (∫ y, v y * -(c.lap y * t.val η y + c.x y * t.dx η y + c.y y * t.dy η y) ∂μ).re := by
  change (∫ y, v y * comm c t η y ∂μ).re = _
  congr 1
  apply integral_congr_ae
  filter_upwards [comm_ae c t η] with y h
  rw [h]

end Rotating.Weak
#print axioms Rotating.Weak.weak_action