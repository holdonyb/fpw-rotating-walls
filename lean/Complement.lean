import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic.Linarith

noncomputable section
namespace Rotating.Solid
open Set Metric

section
variable {X : Type*} [TopologicalSpace X] {U K V : Set X}

/-- The connected collar V ∖ K lets any putative separation of U ∖ K
extend to one of U. -/
theorem remove_closed (hc : IsConnected U) (hk : IsClosed K)
    (hv : IsOpen V) (hkv : K ⊆ V) (hvu : V ⊆ U) (hs : IsConnected (V \ K)) :
    IsConnected (U \ K) := by
  have hi : V \ K ⊆ U \ K := sdiff_subset_sdiff_left hvu
  refine ⟨hs.1.mono hi,?_⟩
  intro a b ha hb cover h1 h2
  have hit {A B : Set X} (ho : IsOpen A) (hp : IsOpen B)
      (hcov : U \ K ⊆ A ∪ B) (hA : ((U \ K) ∩ A).Nonempty) (hB : ((U \ K) ∩ B).Nonempty)
      (he : ((V \ K) ∩ A).Nonempty) : ((U \ K) ∩ (A ∩ B)).Nonempty := by
    have hm : U ⊆ (V ∪ A) ∪ (B \ K) := by
      intro x hx
      by_cases h : x ∈ K
      · exact Or.inl (Or.inl (hkv h))
      rcases hcov ⟨hx,h⟩ with h'|h'
      · exact Or.inl (Or.inr h')
      · exact Or.inr ⟨h',h⟩
    obtain ⟨x,hx,ha'⟩ := hA
    obtain ⟨y,hy,hb'⟩ := hB
    obtain ⟨z,hz,hz',hz'',hn⟩ := hc.2 _ _ (hv.union ho) (hp.sdiff hk) hm
      ⟨x,hx.1,Or.inr ha'⟩ ⟨y,hy.1,hb',hy.2⟩
    rcases hz' with h|h
    · exact (hs.2 _ _ ho hp (hi.trans hcov) he ⟨z,⟨h,hn⟩,hz''⟩).mono
        (fun _ h' => ⟨hi h'.1,h'.2⟩)
    · exact ⟨z,⟨hz,hn⟩,h,hz''⟩
  obtain ⟨p,hp⟩ := hs.1
  rcases cover (hi hp) with h|h
  · exact hit ha hb cover h1 h2 ⟨p,hp,h⟩
  · rw [inter_comm a b]
    exact hit hb ha (by rwa [union_comm]) h2 h1 ⟨p,hp,h⟩

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem unit_collar (hd : 1 < Module.rank ℝ E) {b : ℝ} (hb : 1 < b) :
    IsConnected (ball (0 : E) b \ closedBall 0 1) := by
  let f := fun p : ℝ × E => p.1 • p.2
  have h := ((isConnected_Ioo hb).prod (isConnected_sphere hd (0 : E) zero_le_one)).image
    f (by unfold f;fun_prop)
  have e : f '' (Ioo 1 b ×ˢ sphere (0 : E) 1) = ball 0 b \ closedBall 0 1 := by
    ext x
    constructor
    · rintro ⟨⟨r,y⟩,⟨⟨h1,h2⟩,hy⟩,rfl⟩
      have hp : 0 < r := zero_lt_one.trans h1
      simp [f,mem_ball,mem_closedBall,norm_smul,abs_of_pos hp,
        mem_sphere_zero_iff_norm.mp hy,h2,not_le.mpr h1]
    · simp only [mem_sdiff,mem_ball,mem_closedBall,dist_zero_right,not_le]
      rintro ⟨h2,h1⟩
      have hp := zero_lt_one.trans h1
      refine ⟨(‖x‖,‖x‖⁻¹ • x),⟨⟨h1,h2⟩,?_⟩,smul_inv_smul₀ hp.ne' x⟩
      simp [norm_smul,hp.ne']
  rwa [← e]

variable [ProperSpace E]

theorem remove_disk (hd : 1 < Module.rank ℝ E) {X : Type*} [TopologicalSpace X]
    (e : X ≃ₜ E) {U : Set X} (hc : IsConnected U) (ho : IsOpen U)
    (hi : e ⁻¹' closedBall 0 1 ⊆ U) : IsConnected (U \ (e ⁻¹' closedBall 0 1)) := by
  have h : closedBall (0 : E) 1 ⊆ e.symm ⁻¹' U := by
    intro x hx
    exact hi (show e (e.symm x) ∈ closedBall 0 1 by rwa [e.apply_symm_apply])
  obtain ⟨δ,hδ,he⟩ := (isCompact_closedBall (0 : E) 1).exists_thickening_subset_open
    (ho.preimage e.symm.continuous) h
  rw [thickening_closedBall hδ zero_le_one] at he
  apply remove_closed hc (isClosed_closedBall.preimage e.continuous)
    (isOpen_ball.preimage e.continuous)
    (preimage_mono (closedBall_subset_ball (show (1:ℝ) < δ+1 by linarith)))
  · intro x hx
    simpa using (show e.symm (e x) ∈ U from he hx)
  · exact e.isConnected_preimage.mpr (unit_collar hd (by linarith : 1 < δ+1))

theorem exterior_disks (hd : 1 < Module.rank ℝ E)
    {X ι : Type*} [TopologicalSpace X] [ConnectedSpace X] [Finite ι]
    (D : ι → Set X) (disk : ∀ i, ∃ e : X ≃ₜ E, D i = e ⁻¹' ball 0 1)
    (sep : ∀ i j, i ≠ j → Disjoint (closure (D i)) (closure (D j))) :
    IsConnected (closure (⋃ i, D i))ᶜ := by
  classical
  let B := fun i => closure (D i)
  have h : ∀ s : Set ι, s.Finite → IsConnected (⋃ i ∈ s, B i)ᶜ := by
    intro s hs
    induction s, hs using Set.Finite.induction_on with
    | empty => simpa using (isConnected_univ : IsConnected (univ : Set X))
    | @insert i s hi hs ih =>
      obtain ⟨e,he⟩ := disk i
      have hB : B i = e ⁻¹' closedBall 0 1 := by
        unfold B
        rw [he,← e.preimage_closure,closure_ball _ one_ne_zero]
      have hc : IsClosed (⋃ j ∈ s, B j) := hs.isClosed_biUnion (fun _ _ => isClosed_closure)
      have hm : B i ⊆ (⋃ j ∈ s, B j)ᶜ := by
        intro x hx hx'
        obtain ⟨j,hj⟩ := mem_iUnion.mp hx'
        obtain ⟨hj,hxj⟩ := mem_iUnion.mp hj
        exact Set.disjoint_left.mp (sep i j (by rintro rfl;exact hi hj)) hx hxj
      rw [biUnion_insert,union_comm,compl_union,hB]
      exact remove_disk hd e ih hc.isOpen_compl (hB ▸ hm)
  rw [closure_iUnion_of_finite]
  simpa [B] using h univ (Set.finite_univ)

end Rotating.Solid
#print axioms Rotating.Solid.exterior_disks
#print axioms Rotating.Solid.remove_disk
