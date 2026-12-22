import PhysicalPair
import AnalyticBoundary
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section
namespace Rotating.Solid
open Set Metric Filter Topology
open scoped RealInnerProductSpace

/-- The disk coordinate map need only have a strict differential on
the rim. Only the tangential parametrization is assumed analytic. -/
def SmoothDisk (V : Set XY) : Prop :=
  ∃ e : XY ≃ₜ Point 2, V = e ⁻¹' ball 0 1 ∧
    ∀ x ∈ frontier V,
      (∃ A : XY →L[ℝ] Point 2, HasStrictFDerivAt e A x ∧ Function.Surjective A) ∧
      ∃ (w : ℝ → XY) (a : ℝ), w a = x ∧ AnalyticAt ℝ w a ∧ deriv w a ≠ 0 ∧
        ∀ᶠ t in 𝓝 a, w t ∈ frontier V

theorem SmoothDisk.profile {V : Set XY} (hv : SmoothDisk V) : Profile V := by
  obtain ⟨e,rfl,h⟩ := hv
  refine ⟨isOpen_ball.preimage e.continuous,e.isConnected_preimage.mpr
    (isConnected_ball zero_lt_one),?_,?_,?_⟩
  · rw [← e.image_symm]
    exact ((isCompact_closedBall (0 : Point 2) 1).image e.symm.continuous).isBounded.subset
      (image_mono ball_subset_closedBall)
  · intro x hx
    obtain ⟨⟨A,hA,hs⟩,w,a,rfl,ha,hw,hz⟩ := h x hx
    let f := fun y => ‖e y‖ ^ 2 - 1
    have front (y : XY) : y ∈ frontier (e ⁻¹' ball 0 1) ↔ ‖e y‖ = 1 := by
      rw [← e.preimage_frontier,frontier_ball _ one_ne_zero]
      exact mem_sphere_zero_iff_norm
    have inside (y : XY) : y ∈ e ⁻¹' ball 0 1 ↔ f y < 0 := by
      rw [mem_preimage,mem_ball,dist_zero_right]
      unfold f
      constructor <;> intro <;> nlinarith [norm_nonneg (e y)]
    have edge (y : XY) : y ∈ frontier (e ⁻¹' ball 0 1) ↔ f y = 0 := by
      rw [front]
      unfold f
      constructor <;> intro <;> nlinarith [norm_nonneg (e y)]
    have hd := ((hasStrictFDerivAt_norm_sq (e (w a))).comp (w a) hA).sub_const 1
    have hn : (2 • innerSL ℝ (e (w a))).comp A ≠ 0 := by
      intro he
      obtain ⟨b,hb⟩ := hs (e (w a))
      have ht := DFunLike.congr_fun he b
      simp [two_smul,hb,(front _).mp hx] at ht
    obtain ⟨g,hg,h0,hdg,he⟩ := upgrade ha hw (f := f) hd hn
      (hz.mono fun t ht => (edge _).mp ht)
    refine ⟨g,hg,h0,hdg,?_⟩
    filter_upwards [he] with y hy
    exact ⟨(inside y).trans hy.1,(edge y).trans hy.2⟩
  · rw [← e.image_symm]
    exact ⟨(e.symm.image _).symm⟩

theorem disk_of_wall {V : Set XY} (e : XY ≃ₜ Point 2) (he : V = e ⁻¹' ball 0 1)
    (hd : ∀ x ∈ frontier V,
      ∃ A : XY →L[ℝ] Point 2, HasStrictFDerivAt e A x ∧ Function.Surjective A)
    (L : ℂ ≃L[ℝ] XY) (b : XY) (w : ℝ → ℂ) (hw : Orbits.Regular w)
    (rim : frontier V = range (fun t => b + L (w t))) : SmoothDisk V := by
  refine ⟨e,he,fun x hx => ⟨hd _ hx,?_⟩⟩
  rw [rim] at hx
  obtain ⟨a,rfl⟩ := hx
  have ha := hw.1 a (mem_univ _)
  refine ⟨fun t => b + L (w t),a,rfl,(analyticAt_const (v := b)).add
    ((L.toContinuousLinearMap.analyticAt _).comp ha),?_,?_⟩
  · have h := (L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt a
      ha.differentiableAt.hasDerivAt).const_add b
    exact h.deriv.symm ▸ (show L (deriv w a) ≠ 0 from
      fun heq => hw.2.1 a (L.injective (heq.trans (map_zero L).symm)))
  · exact Eventually.of_forall fun t => by rw [rim];exact ⟨t,rfl⟩

theorem profiles_of_disks {m : ℕ} (D : Fin m → Set XY)
    (h : ∀ i, SmoothDisk (D i))
    (sep : ∀ i j, i ≠ j → Disjoint (closure (D i)) (closure (D j))) :
    Profiles (⋃ i, D i) := by
  refine ⟨exterior_disks (dim (n := 2) le_rfl) D ?_ sep,m,D,rfl,
    fun i => (h i).profile,sep⟩
  intro i
  obtain ⟨e,he,_⟩ := h i
  exact ⟨e,he⟩

end Rotating.Solid
#print axioms Rotating.Solid.disk_of_wall
#print axioms Rotating.Solid.profiles_of_disks
