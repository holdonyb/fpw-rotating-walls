import TraceReader

noncomputable section
namespace Rotating.TraceReader
open FPW FPW.StripPacked Set MeasureTheory
variable {T : ℝ}

def atMode (T : ℝ) (s : ℕ) (j : ℤ) : PathSpace T →L[ℝ] C(Icc (0:ℝ) T,ℂ) := by
  let w : C(Icc (0:ℝ) T,ℝ) :=
    ⟨fun x => weight T s j x, (weight_continuous T s j).comp continuous_subtype_val⟩
  let E := lp.evalCLM ℝ (fun _ : ℤ => ℂ) 2 j
  let M : PathSpace T →ₗ[ℝ] C(Icc (0:ℝ) T,ℂ) := {
    toFun := fun u => ⟨fun x => w x • E (u x),w.continuous.smul (E.continuous.comp u.continuous)⟩
    map_add' := fun u v => ContinuousMap.ext fun x => by
      simp only [ContinuousMap.coe_mk,ContinuousMap.add_apply,map_add,smul_add]
    map_smul' := fun c u => ContinuousMap.ext fun x => by
      simp only [ContinuousMap.coe_mk,ContinuousMap.smul_apply,map_smul,RingHom.id_apply]
      exact smul_comm _ _ _ }
  apply M.mkContinuous ‖w‖
  intro u
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  change ‖w x • (u x) j‖ ≤ _
  rw [norm_smul]
  exact mul_le_mul (w.norm_coe_le_norm x)
    ((lp.norm_apply_le_norm (by norm_num) (u x) j).trans (u.norm_coe_le_norm x))
    (norm_nonneg _) (norm_nonneg _)

def low (T : ℝ) (s K : ℕ) : PathSpace T →L[ℝ] StripPacked T :=
  ∑ j ∈ Finset.Icc (-(K:ℤ)) (K:ℤ),
    (lp.singleContinuousLinearMap ℝ (fun _ : ℤ => C(Icc (0:ℝ) T,ℂ)) 2 j).comp (atMode T s j)

theorem low_raw (s K : ℕ) (u : PathSpace T) (j : ℤ) {x : ℝ} (hx : x ∈ Icc 0 T) :
    raw s (low T s K u) j x =
      if K < j.natAbs then 0 else u ⟨x,hx⟩ j := by
  rw [raw_at _ _ _ hx,low,sum_apply,lp.coeFn_sum]
  simp only [Finset.sum_apply,ContinuousLinearMap.comp_apply,lp.singleContinuousLinearMap_apply]
  by_cases h : K < j.natAbs
  · rw [if_pos h,Finset.sum_eq_zero]
    · simp
    intro i hi
    rw [Finset.mem_Icc] at hi
    exact lp.single_apply_ne _ _ _ (by omega)
  · have he : j ∈ Finset.Icc (-(K:ℤ)) (K:ℤ) := by rw [Finset.mem_Icc];omega
    rw [if_neg h,Finset.sum_eq_single_of_mem j he,lp.single_apply_self]
    · exact inv_smul_smul₀ (weight_pos T s j x).ne' _
    · intro i _ hij
      exact lp.single_apply_ne _ _ _ (Ne.symm hij)

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

def terminal (hT : 0 < T) (M : H →L[ℝ] Source × Source) : H →L[ℝ] StripEndpoint :=
  (ContinuousMap.evalCLM ℝ (⟨T,hT.le,le_rfl⟩ : Icc (0:ℝ) T)).comp ((read hT).comp M)

def finiteModes (hT : 0 < T) (s K : ℕ) (M : H →L[ℝ] Source × Source) :
    H →L[ℝ] StripPacked T := (low T s K).comp ((read hT).comp M)

theorem samples (hT : 0 < T) (s K : ℕ) (M : H →L[ℝ] Source × Source) (v : H)
    (u f g : ℝ → StripEndpoint)
    (ef : ⇑(M v).1 =ᵐ[volume] f) (eg : ⇑(M v).2 =ᵐ[volume] g)
    (hc : ContinuousOn u (Icc 0 T))
    (hf : ∀ t ∈ Ioo 0 T, HasDerivAt (fun x => x • u x) (f t) t)
    (hg : ∀ t ∈ Ioo 0 T, HasDerivAt u (g t) t) :
    (∀ j, endpoint 0 (terminal hT M v) j = u T j) ∧
    ∀ j, EqOn (raw s (finiteModes hT s K M v) j)
      (stripLower K (fun i t => u t i) j) (Icc 0 T) := by
  have h := read_eq hT (M v).1 (M v).2 u f g ef eg hc hf hg
  constructor
  · have he : terminal hT M v = u T := h ⟨T,hT.le,le_rfl⟩
    intro j
    simp [he,endpoint]
  · intro j x hx
    change raw s (low T s K (read hT ((M v).1,(M v).2))) j x = _
    rw [low_raw _ _ _ _ hx,h]
    rfl

end Rotating.TraceReader
#print axioms Rotating.TraceReader.low_raw
#print axioms Rotating.TraceReader.samples
