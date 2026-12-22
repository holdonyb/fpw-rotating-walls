import RimEquation

noncomputable section
namespace Rotating.Energy.Meridian
open Set MeasureTheory Filter Topology Shell Weak Metric Mask Solid Incident
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096

def incoming (μ τ : ℝ) : Wave 2 := fun x => incidentValue μ τ (x 0) (x 1)
def zeroth (μ τ y : ℝ) : ℂ := 1 - (↑(μ * (μ-1) * τ^2 / (1+τ*y)^2 : ℝ) : ℂ)

variable {μ τ a y R : ℝ} {x : Plane}

theorem incoming_smooth (μ : ℝ) (hp : 0 < 1+τ*x 1) :
    ContDiffAt ℝ 2 (incoming μ τ) x := by
  have h : ContDiffAt ℝ 2 (fun z : Plane => 1+τ*z 1) x := by fun_prop
  have h1 := Complex.ofRealCLM.contDiff.contDiffAt.comp x (h.rpow_const_of_ne (p := μ) hp.ne')
  have h2 : ContDiffAt ℝ 2 (fun z : Plane => (z 0 : ℂ)) x := Complex.ofRealCLM.contDiff.contDiffAt.comp x
    (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ).contDiff.contDiffAt
  exact h1.mul ((contDiffAt_const (c := Complex.I)).mul h2).cexp

theorem inc_dx (μ τ y a : ℝ) :
    HasDerivAt (fun s => incidentValue μ τ s y) (Complex.I * incidentValue μ τ a y) a := by
  have hd := (((hasDerivAt_id' a).ofReal_comp.const_mul Complex.I).cexp).const_mul
    ((↑((1+τ*y)^μ : ℝ)) : ℂ)
  convert! hd using 1
  simp only [incidentValue,Complex.ofReal_one]
  ring

theorem inc_dy (μ a : ℝ) (hp : 0 < 1+τ*y) :
    HasDerivAt (incidentValue μ τ a)
      (↑(μ*τ) * incidentValue (μ-1) τ a y) y := by
  have hd := slope (hasDerivAt_const y a) (hasDerivAt_id' y)
    (hasDerivAt_const y (1:ℂ)) μ τ hp
  simpa [incidentSlope,Complex.real_smul] using hd

theorem inc_dxx (μ τ y a : ℝ) :
    deriv (deriv (fun s => incidentValue μ τ s y)) a = -incidentValue μ τ a y := by
  rw [show deriv (fun s => incidentValue μ τ s y) =
    (fun x => Complex.I * incidentValue μ τ x y) from funext fun s => (inc_dx μ τ y s).deriv,
    ((inc_dx μ τ y a).const_mul Complex.I).deriv,
    ← mul_assoc,← sq,Complex.I_sq,neg_one_mul]

theorem inc_dyy (μ a : ℝ) (hp : 0 < 1+τ*y) :
    deriv (deriv (incidentValue μ τ a)) y =
      (↑(μ*(μ-1)*τ^2/(1+τ*y)^2 : ℝ) : ℂ) * incidentValue μ τ a y := by
  have he : deriv (incidentValue μ τ a) =ᶠ[𝓝 y]
      fun r => ↑(μ*τ) * incidentValue (μ-1) τ a r := by
    filter_upwards [(isOpen_lt continuous_const (show Continuous (fun r : ℝ => 1+τ*r)
      by fun_prop)).mem_nhds hp] with r hr
    exact (inc_dy μ a hr).deriv
  rw [he.deriv_eq,((inc_dy (μ-1) a hp).const_mul (↑(μ*τ) : ℂ)).deriv,
    incidentValue,incidentValue,Real.rpow_sub_one hp.ne',Real.rpow_sub_one hp.ne']
  have hne := Complex.ofReal_ne_zero.mpr hp.ne'
  rw [Complex.ofReal_div,Complex.ofReal_div,Complex.ofReal_div,Complex.ofReal_pow]
  field_simp
  push_cast
  ring

theorem incoming_eq (μ : ℝ) (hp : 0 < 1+τ*x 1) :
    lap (incoming μ τ) x + zeroth μ τ (x 1) * incoming μ τ x = 0 := by
  have he : slice 0 (incidentValue μ τ) = incoming μ τ := by ext z; simp [slice,incoming]
  have h := lap_slice (U := incidentValue μ τ) (R := 0) (x := x)
    (by rw [he]; exact incoming_smooth μ hp)
  rw [he,zero_add,inc_dxx,inc_dyy _ _ hp] at h
  rw [h,zeroth,incoming]
  ring

theorem zeroth_eq (n : ℕ) (hr : 0 < R) (y : ℝ) :
    zeroth (exponent n) R⁻¹ y =
      1 - ((((↑(n+2:ℕ):ℂ)-2)*(↑(n+2:ℕ)-4)/4)/((R+y:ℝ):ℂ)^2) := by
  have he : (exponent n * (exponent n-1) * R⁻¹^2 / (1+R⁻¹*y)^2 : ℝ) =
      (((↑(n+2:ℕ):ℝ)-2)*(↑(n+2:ℕ)-4)/4)/(R+y)^2 := by
    rw [show 1+R⁻¹*y = (R+y)/R by field_simp,div_pow,div_div_eq_mul_div]
    congr 1
    unfold exponent
    push_cast
    field_simp
    ring
  rw [zeroth,he]
  push_cast
  rfl

theorem total_eq (n : ℕ) (hr : 0 < R) (hx : 0 < R+x 1) {w : Wave 2}
    (hw : ContDiffAt ℝ 2 w x) (h : reduced (n+2) R w x = 0) :
    lap (w + incoming (exponent n) R⁻¹) x + zeroth (exponent n) R⁻¹ (x 1) *
      (w + incoming (exponent n) R⁻¹) x = 0 := by
  have hp : 0 < 1+R⁻¹*x 1 := by
    rw [show 1+R⁻¹*x 1 = (R+x 1)/R by field_simp]
    exact div_pos hx hr
  have he := incoming_eq (exponent n) hp
  rw [lap_add_at hw (incoming_smooth _ hp),Pi.add_apply]
  rw [zeroth_eq n hr] at he ⊢
  unfold reduced at h
  linear_combination he - h

end Rotating.Energy.Meridian
#print axioms Rotating.Energy.Meridian.total_eq
