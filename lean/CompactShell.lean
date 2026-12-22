import MeridianReturn
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

noncomputable section
namespace Rotating.Shell
open Filter Metric Topology Set MeasureTheory
variable {X Y E : Type*} [MetricSpace X] [CompactSpace X]
  [TopologicalSpace Y] [CompactSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem compact_transfer (B : E →L[ℝ] C(Y,ℂ) →L[ℝ] ℂ) (K : C(X × Y,ℂ)) :
    IsCompactOperator (transfer B K) := by
  let T := transfer B K
  let j := ContinuousMap.isometryEquivBoundedOfCompact X ℂ
  let A := (fun u => j (T u)) '' closedBall 0 1
  have hn (u : E) (h : u ∈ closedBall 0 1) : ‖u‖ ≤ 1 := by
    rwa [mem_closedBall,dist_zero_right] at h
  have hs : ∀ f x, f ∈ A → f x ∈ closedBall (0:ℂ) ‖T‖ := by
    rintro _ x ⟨u,hu,rfl⟩
    rw [mem_closedBall,dist_zero_right]
    exact ((T u).norm_coe_le_norm x).trans
      ((T.le_opNorm u).trans (mul_le_of_le_one_right (norm_nonneg _) (hn _ hu)))
  have he : Equicontinuous (fun f : A => (f.val : X → ℂ)) := by
    intro x
    apply Metric.equicontinuousAt_iff.mpr
    intro ε hε
    have h0 : Continuous (fun y => ‖B‖ * ‖K.curry x - K.curry y‖) := by fun_prop
    have hh : ∀ᶠ y in 𝓝 x, ‖B‖ * ‖K.curry x - K.curry y‖ < ε :=
      (h0.tendsto x).eventually_lt_const (by simpa using hε)
    obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp hh
    refine ⟨δ,hδ,?_⟩
    rintro y hy ⟨_,u,hu,rfl⟩
    change dist (B u (K.curry x)) (B u (K.curry y)) < ε
    rw [dist_eq_norm,← map_sub]
    exact ((B u).le_opNorm _).trans_lt ((mul_le_mul_of_nonneg_right
      ((B.le_opNorm u).trans (mul_le_of_le_one_right (norm_nonneg _) (hn _ hu)))
      (norm_nonneg _)).trans_lt (hb hy))
  have hc := BoundedContinuousFunction.arzela_ascoli _ (isCompact_closedBall _ _) A hs he
  apply (isCompactOperator_iff_image_closedBall_subset_compact T.toLinearMap one_pos).mpr
  refine ⟨j.symm '' closure A,hc.image j.symm.continuous,?_⟩
  rintro _ ⟨u,hu,rfl⟩
  exact ⟨j (T u),subset_closure ⟨u,hu,rfl⟩,j.symm_apply_apply _⟩

end Rotating.Shell
#print axioms Rotating.Shell.compact_transfer
