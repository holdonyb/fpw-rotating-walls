import PullMetric
import Mathlib.MeasureTheory.Function.Holder
noncomputable section
namespace Rotating.Energy
open MeasureTheory Weak Filter Topology
open scoped ENNReal RealInnerProductSpace
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

abbrev Coef := Lp ℝ ∞ (volume : Measure Plane)
abbrev Op := Square →L[ℝ] Square
def multiply : Coef →L[ℝ] Op :=
  (ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)).holderL volume ∞ 2 2

theorem multiply_ae (a : Coef) (f : Square) :
    ⇑(multiply a f) =ᵐ[volume] fun x => a x • f x :=
  (ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)).coeFn_holder a f

def slot (i : Option (Fin 2)) : Bundle →L[ℝ] Square := PiLp.proj 2 _ i
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (ι : V →L[ℝ] Bundle)
def testSlot (i : Option (Fin 2)) : Square →L[ℝ] Dual V :=
  ((ip Square).flip.comp ((slot i).comp ι)).flip

def entry (i j : Option (Fin 2)) : Op →L[ℝ] Bundle →L[ℝ] Dual V :=
  (ContinuousLinearMap.compL ℝ Bundle Square (Dual V) (testSlot ι i)).comp
    ((ContinuousLinearMap.compL ℝ Bundle Square Square).flip (slot j))

theorem entry_apply (i j : Option (Fin 2)) (a : Op) (u : Bundle) (v : V) :
    entry ι i j a u v = ⟪a (u j),(ι v) i⟫ := rfl

def form (M : Fin 2 → Fin 2 → Op) (q : Op) : Bundle →L[ℝ] Dual V :=
  (∑ i, ∑ j, entry ι (some i) (some j) (M i j)) + entry ι none none q

def weakOp (M : Fin 2 → Fin 2 → Op) (q : Op) : V →L[ℝ] Dual V :=
  (form ι M q).comp ι

def lifting (M : Fin 2 → Fin 2 → Op) (q : Op) (v : Bundle) : Dual V :=
  -(form ι M q v)

theorem form_apply (M : Fin 2 → Fin 2 → Op) (q : Op) (u : Bundle) (v : V) :
    form ι M q u v = (∑ i, ∑ j, ⟪M i j (u (some j)),(ι v) (some i)⟫) +
      ⟪q (u none),(ι v) none⟫ := by
  simp only [form,add_apply,sum_apply,entry_apply]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}
  {M : X → Fin 2 → Fin 2 → Op} {q : X → Op}

theorem post {U W : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : U →L[ℝ] W)
    {f : X → U} (hf : AnalyticAt ℝ f x) : AnalyticAt ℝ (fun z => L (f z)) x :=
  (L.analyticAt _).comp hf

theorem form_analytic (hM : ∀ i j, AnalyticAt ℝ (fun y => M y i j) x)
    (hq : AnalyticAt ℝ q x) :
    AnalyticAt ℝ (fun y => form ι (M y) (q y)) x := by
  have hc (i j : Fin 2) :
      AnalyticAt ℝ (fun y => entry ι (some i) (some j) (M y i j)) x :=
    post (U := Op) (W := Bundle →L[ℝ] Dual V) (entry ι (some i) (some j)) (hM i j)
  have h1 (i : Fin 2) :
      AnalyticAt ℝ (fun y => ∑ j, entry ι (some i) (some j) (M y i j)) x := by
    simp only [Fin.sum_univ_two]
    exact (hc i 0).add (hc i 1)
  have h2 : AnalyticAt ℝ (fun y => entry ι none none (q y)) x :=
    post (U := Op) (W := Bundle →L[ℝ] Dual V) (entry ι none none) hq
  unfold form
  simp only [Fin.sum_univ_two] at h1 ⊢
  exact ((h1 0).add (h1 1)).add h2

theorem form_data {v : X → Bundle}
    (hM : ∀ i j, AnalyticAt ℝ (fun y => M y i j) x)
    (hq : AnalyticAt ℝ q x) (hv : AnalyticAt ℝ v x) :
    AnalyticAt ℝ (fun y => weakOp ι (M y) (q y)) x ∧
    AnalyticAt ℝ (fun y => lifting ι (M y) (q y) (v y)) x := by
  have hf := form_analytic ι (M := M) hM hq
  constructor
  · exact (ContinuousLinearMap.analyticAt (F := V →L[ℝ] Dual V)
      ((ContinuousLinearMap.compL ℝ V Bundle (Dual V)).flip ι) _).comp hf
  · exact (((ContinuousLinearMap.apply ℝ (Dual V)).analyticAt_bilinear _).comp₂ hv hf).neg

theorem form_base (Ω : Set Plane) : weakOp (space Ω).subtypeL (fun i j => if i = j then 1 else 0) (-1) = helm Ω := by
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  change form (space Ω).subtypeL _ _ u.val v = _
  rw [form_apply,helm_apply]
  simp [derivative,restrictValue,sub_eq_add_neg,apply_ite]

end Rotating.Energy
#print axioms Rotating.Energy.form_base
#print axioms Rotating.Energy.form_data
#print axioms Rotating.Energy.multiply_ae
