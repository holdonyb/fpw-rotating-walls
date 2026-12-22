import FPW.StripInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
namespace Rotating.TraceReader
open FPW FPW.StripPacked Set MeasureTheory

abbrev PathSpace (T : ℝ) := C(Icc (0:ℝ) T,StripEndpoint)
abbrev Source := Lp StripEndpoint 1 (volume : Measure ℝ)
variable {T : ℝ}

def primitive (T a : ℝ) (f : Source) : PathSpace T :=
  ⟨fun x => ∫ t in a..x.val, f t,
    (intervalIntegral.continuous_primitive (fun _ _ => (L1.integrable_coeFn f).intervalIntegrable) a).comp
      continuous_subtype_val⟩

def integrate (T a : ℝ) : Source →L[ℝ] PathSpace T := by
  let M : Source →ₗ[ℝ] PathSpace T := {
    toFun := primitive T a
    map_add' := by
      intro f g
      apply ContinuousMap.ext
      intro x
      change (∫ t in a..x.val, (f+g) t) = (∫ t in a..x.val, f t) + ∫ t in a..x.val, g t
      rw [← intervalIntegral.integral_add (L1.integrable_coeFn f).intervalIntegrable
        (L1.integrable_coeFn g).intervalIntegrable]
      exact intervalIntegral.integral_congr_ae
        ((Lp.coeFn_add f g).mono fun _ h _ => h)
    map_smul' := by
      intro c f
      apply ContinuousMap.ext
      intro x
      change (∫ t in a..x.val, (c • f) t) = c • ∫ t in a..x.val, f t
      rw [← intervalIntegral.integral_smul]
      exact intervalIntegral.integral_congr_ae
        ((Lp.coeFn_smul c f).mono fun _ h _ => h) }
  apply M.mkContinuous 1
  intro f
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg f)).mpr
  intro x
  change ‖∫ t in a..x.val, f t‖ ≤ ‖f‖
  apply intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
  rw [L1.norm_eq_integral_norm]
  exact setIntegral_le_integral (L1.integrable_coeFn f).norm
    (Filter.Eventually.of_forall fun _ => norm_nonneg _)

def constantPath (T : ℝ) : StripEndpoint →L[ℝ] PathSpace T := by
  let B : StripEndpoint →ₗ[ℝ] PathSpace T :=
    { toFun := fun z => ContinuousMap.const _ z
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact B.mkContinuous 1 (fun z => by
    rw [one_mul]
    exact (ContinuousMap.norm_le _ (norm_nonneg z)).mpr fun _ => le_rfl)

/-- Inputs are the zero-extended radial derivatives of x • u and u,
respectively. This formula needs no point evaluation of an L¹ class. -/
def read (hT : 0 < T) : (Source × Source) →L[ℝ] PathSpace T :=
  let E := ContinuousMap.evalCLM ℝ (⟨T,hT.le,le_rfl⟩ : Icc (0:ℝ) T)
  let B := constantPath T
  (T⁻¹ • B.comp (E.comp (integrate T 0))).comp (ContinuousLinearMap.fst ℝ _ _) +
    (integrate T T).comp (ContinuousLinearMap.snd ℝ _ _)

theorem read_eq (hT : 0 < T) (f g : Source) (u : ℝ → StripEndpoint)
    (f' g' : ℝ → StripEndpoint) (ef : ⇑f =ᵐ[volume] f') (eg : ⇑g =ᵐ[volume] g')
    (hc : ContinuousOn u (Icc 0 T))
    (hf : ∀ t ∈ Ioo 0 T, HasDerivAt (fun x => x • u x) (f' t) t)
    (hg : ∀ t ∈ Ioo 0 T, HasDerivAt u (g' t) t) (x : Icc 0 T) :
    read hT (f,g) x = u x := by
  have he : (∫ t in (0:ℝ)..T, f t) = T • u T := by
    rw [intervalIntegral.integral_congr_ae (g := f') (ef.mono fun _ h _ => h)]
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le
      (continuousOn_id.smul hc) hf ((L1.integrable_coeFn f).congr ef).intervalIntegrable
    simpa using h
  have hd : (∫ t in x.val..T, g t) = u T - u x := by
    rw [intervalIntegral.integral_congr_ae (g := g') (eg.mono fun _ h _ => h)]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le x.property.2
      (hc.mono (Icc_subset_Icc_left x.property.1))
      (fun t ht => hg t ⟨x.property.1.trans_lt ht.1,ht.2⟩)
      ((L1.integrable_coeFn g).congr eg).intervalIntegrable
  change T⁻¹ • (∫ t in (0:ℝ)..T, f t) + (∫ t in T..x.val, g t) = u x
  rw [he,inv_smul_smul₀ hT.ne',intervalIntegral.integral_symm,hd]
  abel

end Rotating.TraceReader
#print axioms Rotating.TraceReader.read_eq
