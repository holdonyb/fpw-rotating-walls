import WallLimit

noncomputable section
namespace Rotating.Solid
open Set Metric Topology Filter
variable {n : ℕ} {R : ℝ} {V : Set (ℝ × ℝ)}

def split (n : ℕ) : Point (n+1) ≃L[ℝ] ℝ × Point n :=
  LinearEquiv.toContinuousLinearEquiv
    { (splitPoint n).toEquiv with
      map_add' := by
        intro x y
        change splitPoint n (x+y) = splitPoint n x + splitPoint n y
        simp only [splitPoint_apply]
        rfl
      map_smul' := by
        intro t x
        change splitPoint n (t • x) = t • splitPoint n x
        simp only [splitPoint_apply]
        rfl }

def body (n : ℕ) (R : ℝ) (V : Set (ℝ × ℝ)) := split n ⁻¹' revolved (Point n) R V

theorem section_iff (x : Point (n+1)) :
    x ∈ body n R V ↔ (x 0,‖transverse x‖-R) ∈ V := by
  change meridian R (splitPoint n x) ∈ V ↔ _
  rw [splitPoint_apply]
  rfl

def Above (R : ℝ) (V : Set (ℝ × ℝ)) : Prop := ∀ p ∈ closure V, 0 < R+p.2

def Profile (V : Set (ℝ × ℝ)) : Prop :=
  IsOpen V ∧ IsConnected V ∧ Bornology.IsBounded V ∧
  (∀ x ∈ frontier V, ∃ φ : ℝ × ℝ → ℝ, AnalyticAt ℝ φ x ∧ φ x = 0 ∧
    fderiv ℝ φ x ≠ 0 ∧ ∀ᶠ p in 𝓝 x, (p ∈ V ↔ φ p < 0) ∧ (p ∈ frontier V ↔ φ p = 0)) ∧
  Nonempty (V ≃ₜ ball (0 : Point 2) 1)

theorem body_closure (h : Above R V) :
    closure (body n R V) = body n R (closure V) := by
  change closure ((split n).toHomeomorph ⁻¹' revolved (Point n) R V) = _
  rw [← (split n).toHomeomorph.preimage_closure,rotation_closure h]
  rfl

theorem body_frontier (ho : IsOpen V) (h : Above R V) :
    frontier (body n R V) = body n R (frontier V) := by
  change frontier ((split n).toHomeomorph ⁻¹' revolved (Point n) R V) = _
  rw [← (split n).toHomeomorph.preimage_frontier,rotation_frontier ho h]
  rfl

theorem body_regular (h : Above R V) (hv : Profile V) : regular (body n R V) := by
  intro x hx
  have hf := body_frontier (n := n) hv.1 h
  rw [hf] at hx
  let L := split n
  have hx' : meridian R (L x) ∈ frontier V := hx
  obtain ⟨φ,ha,hz,hn,he⟩ := hv.2.2.2.1 _ hx'
  have hp : 0 < ‖(L x).2‖ := by
    simpa [meridian] using h _ (frontier_subset_closure hx')
  obtain ⟨hc,hd⟩ := rotation_regular hp ha hn
  have hl := L.toContinuousLinearMap.analyticAt x
  refine ⟨(φ ∘ meridian R) ∘ L,hc.comp hl,hz,?_,?_⟩
  · rw [(hc.hasStrictFDerivAt.hasFDerivAt.comp x L.toContinuousLinearMap.hasFDerivAt).fderiv]
    intro h0
    apply hd
    apply ContinuousLinearMap.ext
    intro y
    obtain ⟨w,rfl⟩ := L.surjective y
    exact DFunLike.congr_fun h0 w
  · obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp
      ((((meridian_continuous R).comp L.continuous).tendsto x) he)
    exact ⟨δ,hδ,fun y hy => by rw [hf];exact hb hy⟩

theorem dim (hn : 2 ≤ n) : 1 < Module.rank ℝ (Point n) := by
  apply Module.one_lt_rank_of_one_lt_finrank
  rw [finrank_euclideanSpace,Fintype.card_fin]
  exact hn

theorem image_revolved (h : Above R V) :
    (fun q : (ℝ × ℝ) × Point n => liftRay R q.2 q.1) ''
      (V ×ˢ sphere (0 : Point n) 1) = revolved (Point n) R V := by
  ext z
  constructor
  · rintro ⟨⟨p,w⟩,⟨hp,hw⟩,rfl⟩
    change meridian R (liftRay R w p) ∈ V
    rw [ray_section (mem_sphere_zero_iff_norm.mp hw) (h _ (subset_closure hp)).le]
    exact hp
  · intro hz
    have hp : 0 < ‖z.2‖ := by
      simpa [meridian] using h (meridian R z) (subset_closure hz)
    obtain ⟨w,hw,he⟩ := fixed_ray (R := R) hp
    exact ⟨(meridian R z,w),⟨hz,mem_sphere_zero_iff_norm.mpr hw⟩,he⟩

theorem body_component (hn : 2 ≤ n) (h : Above R V) (hv : Profile V) :
    component (body n R V) := by
  let L := split n
  let H := L.toHomeomorph
  let f := fun q : (ℝ × ℝ) × Point n => liftRay R q.2 q.1
  have hc : Continuous f := by unfold f liftRay;fun_prop
  have ht := isConnected_sphere (dim hn) (0 : Point n) zero_le_one
  refine ⟨(hv.1.preimage (meridian_continuous R)).preimage L.continuous,?_,?_,
    body_regular h hv,?_⟩
  · apply H.isConnected_preimage.mpr
    rw [← image_revolved h]
    exact (hv.2.1.prod ht).image f hc.continuousOn
  · change Bornology.IsBounded (H ⁻¹' revolved (Point n) R V)
    rw [← H.image_symm,← image_revolved h]
    apply L.symm.lipschitz.isBounded_image
    have hb := (hv.2.2.1.isCompact_closure.prod (isCompact_sphere (0 : Point n) 1)).image hc
    exact hb.isBounded.subset (image_mono (prod_mono subset_closure (Subset.refl _)))
  · obtain ⟨e⟩ := hv.2.2.2.2
    change Nonempty (↥(H ⁻¹' revolved (Point n) R V) ≃ₜ _)
    rw [← H.image_symm]
    exact ⟨(H.symm.image _).symm.trans
      ((rotationHomeo (E := Point n) (R := R) (V := V)
        (fun p hp => h p (subset_closure hp))).symm.trans
          (e.prodCongr (Homeomorph.refl _)))⟩

end Rotating.Solid
#print axioms Rotating.Solid.body_component
