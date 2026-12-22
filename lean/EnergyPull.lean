import EnergyForm
noncomputable section
namespace Rotating.Energy
open MeasureTheory Weak Pull FPW.ModeBanach
open scoped RealInnerProductSpace
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

abbrev MatrixField := Fin 2 → Fin 2 → Coef
def principalPart (D : MatrixField) :=
  principal (1 + multiply (D 0 0)) (multiply (D 0 1))
    (multiply (D 1 0)) (1 + multiply (D 1 1))

def volumePart (D : MatrixField) (γ t : ℝ) (y β : Coef) :=
  jac (1 + multiply (D 0 0)) (multiply (D 0 1))
    (multiply (D 1 0)) (1 + multiply (D 1 1)) * potential t (multiply y) (multiply β) γ

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}
  {D : X → MatrixField} {y : X → Coef} {t : X → ℝ}

theorem pull_coeff (γ : ℝ) (β : Coef)
    (hD : ∀ i j, AnalyticAt ℝ (fun z => D z i j) x)
    (hy : AnalyticAt ℝ y x) (ht : AnalyticAt ℝ t x)
    (e : D x = 0) (h : t x = 0) :
    (∀ i j, AnalyticAt ℝ (fun z => principalPart (D z) i j) x) ∧
    AnalyticAt ℝ (fun z => volumePart (D z) γ (t z) (y z) β) x := by
  have hmul (i j : Fin 2) : AnalyticAt ℝ (fun z => multiply (D z i j)) x :=
    post (U := Coef) (W := Op) multiply (hD i j)
  have hmy : AnalyticAt ℝ (fun z => multiply (y z)) x :=
    post (U := Coef) (W := Op) multiply hy
  have h1 := (analyticAt_const (v := (1 : Op))).add (hmul 0 0)
  have h2 := (analyticAt_const (v := (1 : Op))).add (hmul 1 1)
  refine ⟨principal_analytic h1 (hmul 0 1) (hmul 1 0) h2 ?_,?_⟩
  · simp [jac,e]
  · exact ((h1.mul h2).sub ((hmul 0 1).mul (hmul 1 0))).mul
      (potential_analytic ht hmy h (multiply β) γ)

theorem pull_base (Ω : Set Plane) (γ : ℝ) (y β : Coef) :
    weakOp (space Ω).subtypeL (principalPart 0) (volumePart 0 γ 0 y β) = helm Ω := by
  have e : principalPart 0 = (fun i j => if i = j then 1 else 0) := by
    funext i j
    simp [principalPart,principal_one]
  rw [e,show volumePart 0 γ 0 y β = -1 by simp [volumePart,jac,potential_zero]]
  exact form_base Ω

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem pull_analytic (ι : V →L[ℝ] Bundle) (γ : ℝ) (β : Coef)
    (hD : ∀ i j, AnalyticAt ℝ (fun z => D z i j) x)
    (hy : AnalyticAt ℝ y x) (ht : AnalyticAt ℝ t x)
    (e : D x = 0) (h : t x = 0)
    {l : X → Bundle} (hl : AnalyticAt ℝ l x) :
    AnalyticAt ℝ (fun z => weakOp ι (principalPart (D z))
      (volumePart (D z) γ (t z) (y z) β)) x ∧
    AnalyticAt ℝ (fun z => lifting ι (principalPart (D z))
      (volumePart (D z) γ (t z) (y z) β) (l z)) x := by
  obtain ⟨hM,hq⟩ := pull_coeff (D := D) γ β hD hy ht e h
  exact form_data ι (M := fun z => principalPart (D z)) hM hq hl

end Rotating.Energy
#print axioms Rotating.Energy.pull_analytic
#print axioms Rotating.Energy.pull_base
