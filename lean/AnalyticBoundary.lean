import Complement
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
namespace Rotating.Solid
open Filter Topology Set
abbrev XY := ℝ × ℝ

private theorem sign_control {a : ℝ} {f : XY → ℝ}
    (h : HasStrictFDerivAt f (ContinuousLinearMap.snd ℝ ℝ ℝ) (a,0))
    (he : ∀ᶠ t in 𝓝 a, f (t,0) = 0) :
    ∀ᶠ z in 𝓝 ((a,0) : XY), (f z < 0 ↔ z.2 < 0) ∧ (f z = 0 ↔ z.2 = 0) := by
  have ht : Tendsto (fun z : XY => (z,(z.1,(0:ℝ)))) (𝓝 (a,0)) (𝓝 ((a,0),(a,0))) :=
    tendsto_id.prodMk_nhds (continuous_fst.continuousAt.tendsto.prodMk_nhds tendsto_const_nhds)
  filter_upwards [ht.eventually (h.isLittleO.def (show (0:ℝ) < 1/2 by norm_num)),
    continuous_fst.continuousAt.tendsto.eventually he] with z hz hz'
  change ‖f z - f (z.1,0) - (z.2-0)‖ ≤ 1 / 2 * ‖z - (z.1,0)‖ at hz
  rw [hz',sub_zero,sub_zero,Prod.norm_def] at hz
  simp only [Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,sub_zero,
    Real.norm_eq_abs,max_eq_right (abs_nonneg z.2)] at hz
  have h1 := (abs_le.mp hz).1
  have h2 := (abs_le.mp hz).2
  rcases le_total 0 z.2 with h3|h3
  · rw [abs_of_nonneg h3] at h1 h2
    constructor <;> constructor <;> intro <;> linarith
  · rw [abs_of_nonpos h3] at h1 h2
    constructor <;> constructor <;> intro <;> linarith

/-- Upgrade a strict C¹ defining function to an analytic one by
straightening a regular analytic arc. There is no analytic extension
assumption on the original defining function. -/
theorem upgrade {a : ℝ} {w : ℝ → XY} {f : XY → ℝ} {D : XY →L[ℝ] ℝ}
    (ha : AnalyticAt ℝ w a) (hw : deriv w a ≠ 0)
    (hd : HasStrictFDerivAt f D (w a)) (hn : D ≠ 0)
    (hzero : ∀ᶠ t in 𝓝 a, f (w t) = 0) :
    ∃ g : XY → ℝ, AnalyticAt ℝ g (w a) ∧ g (w a) = 0 ∧ fderiv ℝ g (w a) ≠ 0 ∧
      ∀ᶠ y in 𝓝 (w a), (f y < 0 ↔ g y < 0) ∧ (f y = 0 ↔ g y = 0) := by
  obtain ⟨b,hb⟩ : ∃ b, D b ≠ 0 := by
    by_contra! h
    exact hn (ContinuousLinearMap.ext h)
  let v := (D b)⁻¹ • b
  have hv : D v = 1 := by simp [v,hb]
  let H := fun z : XY => w z.1 + z.2 • v
  let x : XY := (a,0)
  have he : H x = w a := by simp [H,x]
  have hH : AnalyticAt ℝ H x :=
    (ha.comp (f := fun z : XY => z.1) ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt x)).add
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt x).smul (analyticAt_const (v := v)))
  let A := fderiv ℝ H x
  have hA := hH.hasStrictFDerivAt
  have fst (t : ℝ) : A (t,0) = t • deriv w a := by
    have h : HasFDerivAt w (A.comp (ContinuousLinearMap.inl ℝ ℝ ℝ)) a := by
      have hm := hA.hasFDerivAt.comp a (ContinuousLinearMap.inl ℝ ℝ ℝ).hasFDerivAt
      simpa [Function.comp_def,H,x] using! hm
    rw [h.hasDerivAt.deriv]
    change A (t,0) = t • A (1,0)
    rw [← map_smul]
    simp
  have snd (t : ℝ) : A (0,t) = t • v := by
    let I := fun s : ℝ => (a,s)
    have hi : HasFDerivAt I (ContinuousLinearMap.inr ℝ ℝ ℝ) 0 :=
      (hasFDerivAt_const (𝕜 := ℝ) a 0).prodMk (hasFDerivAt_id _)
    have h : HasFDerivAt (fun s : ℝ => w a + s • v)
        (A.comp (ContinuousLinearMap.inr ℝ ℝ ℝ)) 0 := hA.hasFDerivAt.comp 0 hi
    have hv' : HasDerivAt (fun s : ℝ => w a + s • v) v 0 := by
      simpa using! (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add (w a))
    have h1 : A (0,1) = v := h.hasDerivAt.deriv.symm.trans hv'.deriv
    rw [← h1,← map_smul]
    simp
  have hz : ∀ᶠ t in 𝓝 a, (f ∘ H) (t,0) = 0 := by simpa [H] using hzero
  have hh : HasStrictFDerivAt f D (H x) := he.symm ▸ hd
  have hcomp : HasStrictFDerivAt (f ∘ H) (D.comp A) x := hh.comp x hA
  have hfst : ∀ t, D (A (t,0)) = 0 := by
    have h := hcomp.hasFDerivAt.comp a (ContinuousLinearMap.inl ℝ ℝ ℝ).hasFDerivAt
    have hz' : (f ∘ H) ∘ (ContinuousLinearMap.inl ℝ ℝ ℝ) =ᶠ[𝓝 a] fun _ => 0 := hz
    have h0 := h.fderiv.symm.trans (hz'.fderiv_eq (𝕜 := ℝ))
    rw [(hasFDerivAt_const (𝕜 := ℝ) (0:ℝ) a).fderiv] at h0
    exact fun t => DFunLike.congr_fun h0 t
  have idD : D.comp A = ContinuousLinearMap.snd ℝ ℝ ℝ := by
    apply ContinuousLinearMap.ext
    rintro ⟨t,u⟩
    change D (A (t,u)) = u
    rw [show (t,u) = ((t,0) : XY) + (0,u) by simp,map_add,map_add,hfst,snd,map_smul,hv]
    simp
  rw [idD] at hcomp
  have hi : Function.Injective A := by
    apply (injective_iff_map_eq_zero A).mpr
    rintro ⟨t,u⟩ h
    have hu : u = 0 := by
      change (ContinuousLinearMap.snd ℝ ℝ ℝ) (t,u) = 0
      rw [← idD,ContinuousLinearMap.comp_apply,h,map_zero]
    subst u
    rw [fst,smul_eq_zero] at h
    simp [h.resolve_right hw]
  let B := (LinearEquiv.ofBijective A.toLinearMap
    ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv
  have hB : HasStrictFDerivAt H B.toContinuousLinearMap x := hA
  let ψ := hB.localInverse H B x
  have hψ : AnalyticAt ℝ ψ (H x) :=
    (hB.toOpenPartialHomeomorph H).analyticAt_symm' (i := B)
      hB.mem_toOpenPartialHomeomorph_source hH hB.hasFDerivAt.fderiv
  rw [← he]
  refine ⟨(ContinuousLinearMap.snd ℝ ℝ ℝ) ∘ ψ,
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _).comp hψ,?_,?_,?_⟩
  · rw [Function.comp_apply,show ψ (H x) = x from hB.localInverse_apply_image]
    rfl
  · rw [(((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).comp (H x)
      hB.to_localInverse.hasFDerivAt).fderiv]
    intro h0
    have h : (B.symm (B (0,1))).2 = 0 := DFunLike.congr_fun h0 (B (0,1))
    rw [B.symm_apply_apply] at h
    exact one_ne_zero h
  · filter_upwards [hB.localInverse_tendsto.eventually (sign_control hcomp hz),
      hB.eventually_right_inverse] with y hy h
    simp only [Function.comp_apply,h] at hy
    exact hy

end Rotating.Solid
#print axioms Rotating.Solid.upgrade
