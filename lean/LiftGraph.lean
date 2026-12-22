import LiftWave
noncomputable section
namespace Rotating.Energy.Coordinates
open Set MeasureTheory Filter Topology Metric Pull Meridian Mask Incident
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096
variable {F : Plane ≃ₜ Plane} {μ τ : ℝ} {δ : Smooth} {D : MatrixField}
    {K : Type} [TopologicalSpace K] {p : C(Plane,K)} {a y : C(K,ℝ)} {l : Bundle}

theorem aligned_jac (ha : Aligned F D) (i j : Fin 2) :
    ∀ᵐ x, mat F x i j = jacValue D i j x := by
  filter_upwards [ha] with x h
  fin_cases i <;> fin_cases j <;> simp_all [jacValue]

theorem lift_graph (hF : ContDiff ℝ 1 F) (ha : Aligned F D)
    (hs : HasCompactSupport ⇑δ)
    (hm : ∀ x ∈ tsupport ⇑δ, a (p x) = F x 0 ∧ y (p x) = F x 1)
    (hc : consistent p (graph δ) μ τ D a y l) :
    l ∈ space univ ∧ ⇑(l none) =ᵐ[volume] liftWave F μ τ δ := by
  have hp (x) (hx : x ∈ tsupport ⇑δ) : 0 < 1+τ*F x 1 := by
    rw [← (hm x hx).2]
    exact hc.1 _
  have hv : ⇑(graph δ none) =ᵐ[volume] ⇑δ := value_ae δ
  have he : ⇑(l none) =ᵐ[volume] liftWave F μ τ δ := by
    filter_upwards [hv,hc.2.1] with x h h'
    rw [h',h,liftWave]
    by_cases hx : x ∈ tsupport ⇑δ
    · rw [(hm x hx).1,(hm x hx).2]
    rw [image_eq_zero_of_notMem_tsupport hx,mul_zero,mul_zero]
  have hd (i : Fin 2) : ⇑(l (some i)) =ᵐ[volume] partialD i (liftWave F μ τ δ) := by
    have hg : ⇑(graph δ (some i)) =ᵐ[volume] partialD i δ := by
      rw [← diff_apply]
      exact value_ae _
    filter_upwards [hv,hg,hc.2.2 i,aligned_jac ha 0 i,aligned_jac ha 1 i] with x h h' ht h0 h1
    rw [ht,h,h',← h0,← h1]
    by_cases hx : x ∈ tsupport ⇑δ
    · rw [(hm x hx).1,(hm x hx).2,lift_gradient hF hp i x hx]
    have hz : liftWave F μ τ δ =ᶠ[𝓝 x] fun _ => 0 := lift_off hx
    simp [incidentSlope,image_eq_zero_of_notMem_tsupport hx,partialD,
      (zero_away hx).fderiv_eq,hz.fderiv_eq]
  have hk : HasCompactSupport (liftWave F μ τ δ) := hs.mul_left
  obtain ⟨t,ht,ht'⟩ := Approx.compact_graph isOpen_univ (lift_smooth hF hp) hk (subset_univ _)
  have eq : t.val = l := by
    apply PiLp.ext
    intro i
    cases i with
    | none => exact Lp.ext (ht.trans he.symm)
    | some j => exact Lp.ext ((ht' j).trans (hd j).symm)
  exact ⟨eq ▸ t.property,he⟩

end Rotating.Energy.Coordinates
#print axioms Rotating.Energy.Coordinates.lift_graph
