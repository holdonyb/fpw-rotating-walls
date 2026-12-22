import IncidentCut
noncomputable section
namespace Rotating.Incident
open Energy MeasureTheory Filter Topology
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1500000
variable {K : Type} [TopologicalSpace K] [CompactSpace K]
    (p : C(Plane,K)) (v : Bundle)

def jacEntry (D : MatrixField) (i j : Fin 2) : Op :=
  (if i = j then 1 else 0) + multiply (D i j)

def jacValue (D : MatrixField) (i j : Fin 2) (u : Plane) : ℝ :=
  (if i = j then 1 else 0) + D i j u

theorem jac_entry (D : MatrixField) (i j : Fin 2) :
    Acts (jacEntry D i j) (jacValue D i j) := by
  unfold jacValue
  by_cases h : i = j
  · simp only [jacEntry,if_pos h]
    exact identity_action.add (scalar_action (D i j))
  · simp only [jacEntry,if_neg h,zero_add]
    exact scalar_action (D i j)

/-- v contains the signed cutoff and its derivatives. f and g are the
incident plane wave with exponents μ and μ−1, respectively. -/
def sectionData (D : MatrixField) (t μ : ℝ) (f g : C(K,ℂ)) :
    Option (Fin 2) → Square
  | none => join p (v none) f
  | some i => join p (v (some i)) f +
      jacEntry D 0 i (join p (v none) (ContinuousMap.const K Complex.I * f)) +
      jacEntry D 1 i (join p (v none) ((μ*t) • g))

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}
  {D : X → MatrixField} {t : X → ℝ} {f g : X → C(K,ℂ)}

theorem analytic_data (μ : ℝ)
    (hD : ∀ i j, AnalyticAt ℝ (fun z => D z i j) x)
    (ht : AnalyticAt ℝ t x) (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    AnalyticAt ℝ (fun z => pack (sectionData p v (D z) (t z) μ (f z) (g z))) x := by
  have ha (i j : Fin 2) : AnalyticAt ℝ (fun z => jacEntry (D z) i j) x :=
    analyticAt_const.add (post (U := Coef) (W := Op) multiply (hD i j))
  have he (i j : Fin 2) {w : X → C(K,ℂ)} (hw : AnalyticAt ℝ w x) :
      AnalyticAt ℝ (fun z => jacEntry (D z) i j (join p (v none) (w z))) x :=
    ((ContinuousLinearMap.apply ℝ Square).analyticAt_bilinear _).comp₂
      (post (U := C(K,ℂ)) (W := Square) (join p (v none)) hw) (ha i j)
  apply pack_at
  rintro (_|i)
  · exact post (U := C(K,ℂ)) (W := Square) (join p (v none)) hf
  · exact ((post (U := C(K,ℂ)) (W := Square) (join p (v (some i))) hf).add
      (he 0 i ((analyticAt_const (v := ContinuousMap.const K Complex.I)).mul hf))).add
      (he 1 i (((analyticAt_const (v := μ)).mul ht).smul hg))

theorem gradient_ae (D : MatrixField) (t μ : ℝ) (f g : C(K,ℂ)) (i : Fin 2) :
    ⇑(sectionData p v D t μ f g (some i)) =ᵐ[volume] fun u =>
      f (p u) * v (some i) u +
      jacValue D 0 i u • (Complex.I * f (p u) * v none u) +
      jacValue D 1 i u • (((μ*t) • g (p u)) * v none u) := by
  let a := join p (v (some i)) f
  let h := ContinuousMap.const K Complex.I * f
  let m := (μ*t) • g
  let b := jacEntry D 0 i (join p (v none) h)
  let c := jacEntry D 1 i (join p (v none) m)
  change ⇑(a+b+c) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_add (a+b) c,Lp.coeFn_add a b,attach_ae p (v (some i)) f,
    jac_entry D 0 i (join p (v none) h),jac_entry D 1 i (join p (v none) m),
    attach_ae p (v none) h,attach_ae p (v none) m] with u h1 h2 h3 h4 h5 h6 h7
  rw [h1,Pi.add_apply,h2,Pi.add_apply]
  change a u = _ at h3
  change b u = _ at h4
  change c u = _ at h5
  change join p (v none) h u = _ at h6
  change join p (v none) m u = _ at h7
  rw [h3,h4,h5,h6,h7]
  rfl

def incidentValue (μ t a y : ℝ) : ℂ :=
  ((1+t*y)^μ : ℝ) * Complex.exp (Complex.I * (a : ℂ))

def incidentSlope (μ t a y da dy : ℝ) (v dv : ℂ) : ℂ :=
  incidentValue μ t a y * dv +
  da • (Complex.I * incidentValue μ t a y * v) +
  dy • (((μ*t) • incidentValue (μ-1) t a y) * v)

theorem slope {a y : ℝ → ℝ} {da dy r : ℝ} {v : ℝ → ℂ} {dv : ℂ}
    (ha : HasDerivAt a da r) (hy : HasDerivAt y dy r) (hv : HasDerivAt v dv r)
    (μ t : ℝ) (h : 0 < 1+t*y r) :
    HasDerivAt (fun s => incidentValue μ t (a s) (y s) * v s)
      (incidentSlope μ t (a r) (y r) da dy (v r) dv) r := by
  have h1 := ((Real.hasDerivAt_rpow_const (p := μ) (Or.inl h.ne')).comp r
    ((hy.const_mul t).const_add 1)).ofReal_comp
  have h2 := (ha.ofReal_comp.const_mul Complex.I).cexp
  convert! (h1.mul h2).mul hv using 1
  simp only [incidentValue,incidentSlope,Complex.real_smul,Function.comp_apply,Pi.mul_apply,
    Complex.ofReal_mul]
  ring

end Rotating.Incident
#print axioms Rotating.Incident.analytic_data
#print axioms Rotating.Incident.gradient_ae
#print axioms Rotating.Incident.slope
