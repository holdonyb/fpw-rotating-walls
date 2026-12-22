import SpectralShape
noncomputable section
namespace Rotating.Shape.Spectral
open Set Filter Topology Metric FPW FPW.ModeBanach FPW.CenterParameters FPW.StripPacked
open Energy Energy.Meridian Energy.PlaneTransfer
open scoped Real ComplexConjugate
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 85000
set_option synthInstance.maxSize 4096

abbrev Control := Place × ℝ
abbrev Operator := Band →L[ℝ] Band

def den (z : Control) : Operator :=
  1 + z.2 • mulReal hT h5 (heightCol z.1)
def divide (z : Control) := Ring.inverse (den z)
def corrected (μ : ℝ) (z : Control) : Band :=
  planar z.1.1 - (μ * (μ-1) * z.2^2) • divide z (divide z (planar z.1.1))

theorem den_base (p : Place) : den (p,0) = 1 := by simp [den]
theorem corrected_base (μ : ℝ) (p : Place) : corrected μ (p,0) = planar p.1 := by
  simp [corrected]

theorem den_an (z : Control) : AnalyticAt ℝ den z := by
  have hp : AnalyticAt ℝ (fun z : Control => z.1) z :=
    (ContinuousLinearMap.fst ℝ Place ℝ).analyticAt z
  have ht := (ContinuousLinearMap.snd ℝ Place ℝ).analyticAt z
  have h : AnalyticAt ℝ (fun v => mulReal hT h5 v) (z.2 • heightCol z.1) :=
    ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := Band) (F := Operator) (mulReal hT h5) _
  have hs : AnalyticAt ℝ (fun v : Control => v.2 • heightCol v.1) z :=
    ht.smul ((height_an _).comp hp)
  unfold den
  simp_rw [← map_smul]
  exact (analyticAt_const (v := (1 : Operator))).add (h.comp (f := fun v : Control => v.2 • heightCol v.1) hs)

theorem divide_an (p : Place) : AnalyticAt ℝ divide (p,0) := by
  have hh : AnalyticAt ℝ (Ring.inverse : Operator → Operator) (den (p,0)) := by
    rw [den_base]; exact analyticAt_inverse (𝕜 := ℝ) (A := Operator) (1:Operatorˣ)
  exact hh.comp (den_an _)

theorem divided (p : Place) : ∀ᶠ z in 𝓝 ((p,0):Control), IsUnit (den z) :=
  by
    have hu : IsUnit (den (p,0)) := by rw [den_base]; exact isUnit_one
    filter_upwards [(den_an (p,0)).continuousAt ((Units.isOpen (R := Operator)).mem_nhds hu)] with z hz
    exact hz

theorem corrected_an (μ : ℝ) (p : Place) : AnalyticAt ℝ (corrected μ) (p,0) := by
  have hp := (ContinuousLinearMap.fst ℝ Place ℝ).analyticAt (p,0)
  have ht : AnalyticAt ℝ (fun z : Control => μ * (μ-1) * z.2^2) (p,0) := by
    have h := (ContinuousLinearMap.snd ℝ Place ℝ).analyticAt (p,0)
    simp only [sq]
    exact (analyticAt_const (v := μ*(μ-1))).mul (h.mul h)
  have hc : AnalyticAt ℝ (fun z : Control => planar z.1.1) (p,0) :=
    (planar_an _).comp ((fst_an _).comp hp)
  have hd := divide_an p
  have h1 := ((ContinuousLinearMap.apply ℝ Band).analyticAt_bilinear _).comp₂ hc hd
  have h2 := ((ContinuousLinearMap.apply ℝ Band).analyticAt_bilinear _).comp₂ h1 hd
  exact hc.sub (ht.smul h2)

variable {z : Control} {x : ℝ}

def denom (z : Control) (x θ : ℝ) : ℝ :=
  1 + z.2 * (mainSurface z.1.1 z.1.2).P x θ 1

theorem divide_eq (hu : IsUnit (den z)) (hx : x ∈ Icc 0 T) (θ : ℝ) (U : Band) :
    (denom z x θ : ℂ) * value (divide z U) x θ = value U x θ := by
  have he : den z (divide z U) = U := DFunLike.congr_fun (Ring.mul_inverse_cancel _ hu) U
  have h : value (divide z U + z.2 • (mulReal hT h5 (heightCol z.1) (divide z U))) x θ =
      value U x θ := congrArg (fun V => value V x θ) he
  rw [value_add _ _ hx,value_real,value_mul _ _ hx,height_value _ _ hx] at h
  rw [denom,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_mul,add_mul,one_mul,mul_assoc]
  exact h

theorem corrected_value (μ : ℝ) (hu : IsUnit (den z)) (hx : x ∈ Icc 0 T) (θ : ℝ) :
    value (corrected μ z) x θ = (mainSurface z.1.1 z.1.2).coeff μ z.2 x θ := by
  have hn : (denom z x θ : ℂ) ≠ 0 := by
    intro he
    have hv := divide_eq hu hx θ (unitMode T)
    rw [he,zero_mul,value_one hx] at hv
    exact zero_ne_one hv
  have hd (U : Band) : value (divide z U) x θ = value U x θ / (denom z x θ : ℂ) :=
    (eq_div_iff hn).mpr ((mul_comm _ _).trans (divide_eq hu hx θ U))
  rw [corrected,value_sub _ _ hx,value_real,hd,hd,planar_value _ z.1.2 hx,
    Surface.coeff,zeroth,← show denom z x θ = 1 + z.2 * (mainSurface z.1.1 z.1.2).P x θ 1 from rfl,Complex.ofReal_div,Complex.ofReal_pow]
  ring

end Rotating.Shape.Spectral
#print axioms Rotating.Shape.Spectral.corrected_an
#print axioms Rotating.Shape.Spectral.corrected_value
