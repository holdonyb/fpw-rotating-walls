import InteriorSolution
noncomputable section
namespace Rotating.Energy.Interior
open Set MeasureTheory Filter Topology Shell Weak Metric Mask Solid Meridian
open scoped RealInnerProductSpace
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096
variable {V : Set Plane} {n : ℕ} {R : ℝ} {r : Annuli} {c : ContDiffBump (0:Plane)}
    {v : C(r.Inner,ℂ)} {field pot : Square}

theorem Tested.near (h : Tested r c v V field pot) (h0 : r.a = 0) (hc : c.rOut < r.b) :
    Tested r c 0 (V ∩ {x | ‖x‖ < c.rIn}) field pot := by
  intro φ hφ
  have hv := hφ.trans inter_subset_left
  have hk := (compact_annulus c.rIn c.rOut).measurableSet
  have hφ' : ⇑(restrictValue V (ofSmooth φ hv)) =ᵐ[volume.restrict (annulus c.rIn c.rOut)]
      ⇑(restrictValue V 0) := by
    rw [map_zero]
    filter_upwards [ae_restrict_of_ae (value_ae φ),ae_restrict_mem hk,
      ae_restrict_of_ae (Lp.coeFn_zero ℂ 2 (volume : Measure Plane))] with x h1 h2 h3
    have hx : x ∉ tsupport ⇑φ := fun hx => (not_lt_of_ge (h2.1)) (hφ hx).2
    exact h1.trans ((image_eq_zero_of_notMem_tsupport hx).trans h3.symm)
  rw [h φ hv,match_continuous r c h0 hc v _ _ hφ',map_zero,map_zero]
  rfl

/-- Near each obstacle the return commutator vanishes on tests.
This step does not assume smooth boundary values of the energy solution. -/
theorem Tested.homogeneous (h : Tested r c v V field pot) (h0 : r.a = 0) (hc : c.rOut < r.b)
    (op : IsOpen V) (pos : ∀ x ∈ V, 0 < R+x 1) {w : Wave 2}
    (reg : ContDiffOn ℝ (↑(⊤:ℕ∞)) w V)
    (he : ⇑field =ᵐ[volume.restrict V] w) (hq : ⇑pot =ᵐ[volume.restrict V] force n R w)
    {x : Plane} (hx : x ∈ V) (hx' : ‖x‖ < c.rIn) : reduced n R w x = 0 := by
  let W := V ∩ {x | ‖x‖ < c.rIn}
  have ho : IsOpen W := op.inter (isOpen_lt continuous_norm continuous_const)
  have hsub : W ⊆ V := inter_subset_left
  have h1 : (down c).Away (annulus r.a r.b) := by
    intro y hy
    refine ⟨0,down_outside c ?_⟩
    rw [dist_zero_right]
    apply hc.trans
    exact lt_of_not_ge (fun h => hy ⟨h0.trans_le (norm_nonneg y),h⟩)
  have eq := local_equation ho (show x ∈ W from ⟨hx,hx'⟩) (down c) (compact_annulus _ _)
    h1 0 (0 : C(r.Inner,ℂ)) (fun _ => rfl) field pot w _ (reg.mono hsub)
    ((force_cont n reg.continuousOn pos).mono hsub)
    (ae_restrict_of_ae_restrict_of_subset hsub he) (ae_restrict_of_ae_restrict_of_subset hsub hq)
    (h.near h0 hc)
  change reduced n R w x = _ at eq
  refine eq.trans (local_constant_source (c := 1) ?_ _)
  filter_upwards [down_inside c (show dist x 0 < c.rIn by rwa [dist_zero_right])] with y hy
  simp [Mask.wave,hy]

end Rotating.Energy.Interior
#print axioms Rotating.Energy.Interior.Tested.homogeneous
