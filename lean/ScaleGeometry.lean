import ScaleLap
noncomputable section
namespace Rotating
open Filter Topology Set Metric
variable {n : ℕ} {k : ℝ} {D E : Set (Point n)}

def changeFrame (hk : 0 < k) (O : Ortho n) : Point n ≃L[ℝ] Point n where
  toFun := dilation k O
  invFun y := O.symm (k⁻¹ • y)
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv x := by
    change O.symm (k⁻¹ • k • O x) = x
    rw [inv_smul_smul₀ hk.ne',O.symm_apply_apply]
  right_inv y := by
    change k • O (O.symm (k⁻¹ • y)) = y
    rw [O.apply_symm_apply,smul_inv_smul₀ hk.ne']
  continuous_toFun := (dilation k O).continuous
  continuous_invFun := by fun_prop

theorem regular_pull (L : Point n ≃L[ℝ] Point n) (hD : regular D) :
    regular (L ⁻¹' D) := by
  have hf : L ⁻¹' frontier D = frontier (L ⁻¹' D) := L.toHomeomorph.preimage_frontier D
  intro x hx
  rw [← hf] at hx
  obtain ⟨φ,ha,hz,hn,r,hr,h⟩ := hD (L x) hx
  have hL : AnalyticAt ℝ L x := L.toContinuousLinearMap.analyticAt _
  refine ⟨φ ∘ L,ha.comp hL,hz,?_,?_⟩
  · rw [(ha.hasStrictFDerivAt.hasFDerivAt.comp x L.toContinuousLinearMap.hasFDerivAt).fderiv]
    intro h0
    apply hn
    ext y
    obtain ⟨w,rfl⟩ := L.surjective y
    exact DFunLike.congr_fun h0 w
  · obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp
      ((L.continuous.tendsto x) (ball_mem_nhds (L x) hr))
    exact ⟨δ,hδ,fun y hy => by rw [← hf]; exact h (L y) (hb hy)⟩

theorem component_pull (L : Point n ≃L[ℝ] Point n) (hD : component D) :
    component (L ⁻¹' D) := by
  obtain ⟨ho,hc,hb,ha,⟨e⟩⟩ := hD
  let H := L.toHomeomorph
  refine ⟨ho.preimage L.continuous,H.isConnected_preimage.mpr hc,?_,regular_pull L ha,?_⟩
  · change Bornology.IsBounded (H ⁻¹' D)
    rw [← H.image_symm]
    exact L.symm.lipschitz.isBounded_image hb
  · change Nonempty (↥(H ⁻¹' D) ≃ₜ _)
    rw [← H.image_symm]
    exact ⟨(H.symm.image D).symm.trans e⟩

theorem admissible_pull (L : Point n ≃L[ℝ] Point n) (hD : admissible D) :
    admissible (L ⁻¹' D) := by
  have hcl (s : Set (Point n)) : L ⁻¹' closure s = closure (L ⁻¹' s) :=
    L.toHomeomorph.preimage_closure s
  obtain ⟨hc,ho,m,V,hV,hv,hd⟩ := hD
  refine ⟨?_,ho.preimage L.continuous,m,(fun i => L ⁻¹' V i),?_,
    fun i => component_pull L (hv i),?_⟩
  · rw [← hcl,← preimage_compl]
    exact L.toHomeomorph.isConnected_preimage.mpr hc
  · rw [← preimage_iUnion,hV]
  · intro i j hij
    rw [← hcl,← hcl]
    exact Disjoint.preimage L (hd i j hij)

theorem strict_pull (L : Point n ≃L[ℝ] Point n) (h : D ⊂ E) :
    L ⁻¹' D ⊂ L ⁻¹' E :=
  ⟨preimage_mono h.1,fun e => h.2 (L.surjective.preimage_subset_preimage_iff.mp e)⟩

end Rotating
#print axioms Rotating.admissible_pull
