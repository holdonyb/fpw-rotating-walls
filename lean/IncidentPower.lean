import EnergyDeform
import Mathlib.Analysis.SpecialFunctions.Exponential
noncomputable section
namespace Rotating.Incident
open Filter Topology NormedSpace
variable {K : Type} [TopologicalSpace K] [CompactSpace K]

theorem eval_real (f : C(K,ℝ)) (u : K) :
    exp f u = Real.exp (f u) := by
  rw [Real.exp_eq_exp_ℝ]
  exact map_exp (ContinuousMap.evalAlgHom ℝ ℝ u) (continuous_eval_const u) f

theorem eval_complex (f : C(K,ℂ)) (u : K) :
    exp f u = Complex.exp (f u) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact map_exp (ContinuousMap.evalAlgHom ℝ ℂ u) (continuous_eval_const u) f

theorem local_log (K : Type) [TopologicalSpace K] [CompactSpace K] :
    ∃ g : C(K,ℝ) → C(K,ℝ), AnalyticAt ℝ g 1 ∧
      ∀ᶠ f in 𝓝 (1 : C(K,ℝ)), ∀ u : K, 0 < f u ∧ g f u = Real.log (f u) := by
  let A := ContinuousLinearEquiv.refl ℝ C(K,ℝ)
  let E : C(K,ℝ) → C(K,ℝ) := exp
  have hd : HasStrictFDerivAt E A.toContinuousLinearMap 0 := hasStrictFDerivAt_exp_zero
  have h0 : E 0 = 1 := exp_zero
  let g := hd.localInverse E A 0
  have h : AnalyticAt ℝ g (E 0) :=
    (hd.toOpenPartialHomeomorph E).analyticAt_symm' (i := A)
      hd.mem_toOpenPartialHomeomorph_source (exp_analytic _)
      hd.hasFDerivAt.fderiv
  rw [← h0]
  refine ⟨g,h,?_⟩
  filter_upwards [hd.eventually_right_inverse] with f hf
  intro u
  have he : Real.exp (g f u) = f u :=
    (eval_real (g f) u).symm.trans (DFunLike.congr_fun hf u)
  rw [← he,Real.log_exp]
  exact ⟨Real.exp_pos _,rfl⟩

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}

theorem weight {t : X → ℝ} {y : X → C(K,ℝ)}
    (ht : AnalyticAt ℝ t x) (hy : AnalyticAt ℝ y x) (e : t x = 0) :
    ∃ W : ℝ → X → C(K,ℝ), (∀ μ, AnalyticAt ℝ (W μ) x) ∧
      ∀ᶠ z in 𝓝 x, ∀ u : K, 0 < 1+t z*y z u ∧
        ∀ μ : ℝ, W μ z u = (1+t z*y z u)^μ := by
  obtain ⟨g,hg,h⟩ := local_log K
  let F := fun z => (1 : C(K,ℝ)) + t z • y z
  have hF : AnalyticAt ℝ F x := analyticAt_const.add (ht.smul hy)
  have h0 : F x = 1 := by simp [F,e]
  rw [← h0] at hg h
  refine ⟨fun μ z => exp (μ • g (F z)),fun μ => ?_,?_⟩
  · exact (exp_analytic _).comp ((analyticAt_const (v := μ)).smul (hg.comp hF))
  filter_upwards [hF.continuousAt.eventually h] with z hz
  intro u
  obtain ⟨hp,he⟩ := hz u
  change 0 < F z u ∧ ∀ μ : ℝ, exp (μ • g (F z)) u = (F z u)^μ
  refine ⟨hp,fun μ => ?_⟩
  rw [eval_real,Real.rpow_def_of_pos hp,ContinuousMap.smul_apply,smul_eq_mul,he,mul_comm]

def complexify : C(K,ℝ) →L[ℝ] C(K,ℂ) := Complex.ofRealCLM.compLeftContinuous ℝ K

def phase (f : C(K,ℝ)) : C(K,ℂ) :=
  exp ((ContinuousMap.const K Complex.I) * complexify f)

theorem wave {t : X → ℝ} {y a : X → C(K,ℝ)}
    (ht : AnalyticAt ℝ t x) (hy : AnalyticAt ℝ y x) (ha : AnalyticAt ℝ a x)
    (e : t x = 0) :
    ∃ W : ℝ → X → C(K,ℂ), (∀ μ, AnalyticAt ℝ (W μ) x) ∧
      ∀ᶠ z in 𝓝 x, ∀ u : K, 0 < 1+t z*y z u ∧
        ∀ μ : ℝ, W μ z u = ((1+t z*y z u)^μ : ℝ) * Complex.exp (Complex.I * (a z u : ℂ)) := by
  obtain ⟨W,hW,h⟩ := weight ht hy e
  have h1 : AnalyticAt ℝ (fun z => phase (a z)) x :=
    (exp_analytic _).comp ((analyticAt_const (v := ContinuousMap.const K Complex.I)).mul
      (Energy.post (U := C(K,ℝ)) (W := C(K,ℂ)) complexify ha))
  refine ⟨fun μ z => complexify (W μ z) * phase (a z),fun μ =>
    (Energy.post (U := C(K,ℝ)) (W := C(K,ℂ)) complexify (hW μ)).mul h1,?_⟩
  filter_upwards [h] with z hz
  intro u
  refine ⟨(hz u).1,fun μ => ?_⟩
  rw [ContinuousMap.mul_apply,phase,eval_complex,← (hz u).2 μ]
  rfl

end Rotating.Incident
#print axioms Rotating.Incident.weight
#print axioms Rotating.Incident.wave
