import Checked
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

noncomputable section
namespace Rotating.Weak
variable {V E D : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]

abbrev Dual (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] := V →L[ℝ] ℝ

theorem coercive_inverse {a : V →L[ℝ] Dual V} (h : IsCoercive a) :
    ∃ L : V ≃L[ℝ] Dual V, L.toContinuousLinearMap = a := by
  let R : V ≃L[ℝ] Dual V := (InnerProductSpace.toDual ℝ V).toContinuousLinearEquiv
  refine ⟨h.continuousLinearEquivOfBilin.trans R,?_⟩
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  exact h.continuousLinearEquivOfBilin_apply v w

theorem compact_shift (a m : V →L[ℝ] Dual V) (hm : IsCompactOperator m)
    (hc : IsCoercive (a + m)) (h0 : ∀ v, a v = 0 → v = 0) :
    Function.Surjective a := by
  obtain ⟨L,hL⟩ := coercive_inverse hc
  let T := L.symm.toContinuousLinearMap.comp m
  have ht : IsCompactOperator T := hm.clm_comp L.symm.toContinuousLinearMap
  have hf (v : V) : L (v - T v) = a v := by
    rw [map_sub]
    have he : L v = a v + m v := DFunLike.congr_fun hL v
    change L v - L (L.symm (m v)) = _
    rw [he,L.apply_symm_apply,add_sub_cancel_right]
  rcases ht.hasEigenvalue_or_mem_resolventSet (one_ne_zero : (1:ℝ) ≠ 0) with h|h
  · obtain ⟨v,hv⟩ := h.exists_hasEigenvector
    have he : T v = v := by simpa using hv.apply_eq_smul
    exact (hv.2 (h0 v (by rw [← hf,he,sub_self,map_zero]))).elim
  · rw [spectrum.mem_resolventSet_iff,map_one,ContinuousLinearMap.isUnit_iff_bijective] at h
    intro f
    obtain ⟨v,hv⟩ := h.2 (L.symm f)
    change v - T v = L.symm f at hv
    exact ⟨v,by rw [← hf,hv,L.apply_symm_apply]⟩

/-- The trace is only required to be onto. No linear lifting operator
is needed. Coercivity and compactness act on the zero-trace space V. -/
theorem with_trace (a : E →L[ℝ] Dual V) (tr : E →L[ℝ] D) (ι : V →L[ℝ] E)
    (m : V →L[ℝ] Dual V)
    (onto : Function.Surjective tr) (inj : Function.Injective ι)
    (zero : ∀ v, tr (ι v) = 0)
    (hm : IsCompactOperator m) (hc : IsCoercive (a.comp ι + m))
    (unique : ∀ e, a e = 0 → tr e = 0 → e = 0) :
    ∃ L : E ≃L[ℝ] Dual V × D, L.toContinuousLinearMap = a.prod tr := by
  have h0 (v : V) (h : a.comp ι v = 0) : v = 0 :=
    inj (by rw [unique (ι v) h (zero v),map_zero])
  have h1 := compact_shift (a.comp ι) m hm hc h0
  have hi : Function.Injective (a.prod tr) := by
    intro u v h
    have eq : a u = a v := congrArg Prod.fst h
    have eq' : tr u = tr v := congrArg Prod.snd h
    exact sub_eq_zero.mp (unique (u-v) (by rw [map_sub,eq,sub_self]) (by rw [map_sub,eq',sub_self]))
  have hs : Function.Surjective (a.prod tr) := by
    rintro ⟨f,g⟩
    obtain ⟨w,hw⟩ := onto g
    obtain ⟨v,hv⟩ := h1 (f-a w)
    change a (ι v) = f - a w at hv
    refine ⟨ι v+w,Prod.ext ?_ ?_⟩
    · change a (ι v+w) = f
      rw [map_add,hv,sub_add_cancel]
    · change tr (ι v+w) = g
      rw [map_add,zero,zero_add,hw]
  exact ⟨ContinuousLinearEquiv.ofBijective (a.prod tr)
    (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr hs),rfl⟩

end Rotating.Weak
#print axioms Rotating.Weak.with_trace