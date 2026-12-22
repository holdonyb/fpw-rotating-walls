import InteriorReturn
noncomputable section
namespace Rotating.Energy.Interior
open Set MeasureTheory Filter Topology Shell Weak Metric Mask Solid Meridian
open scoped RealInnerProductSpace
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096
variable {V K Ω : Set Plane} {n : ℕ} {R a b : ℝ}

def Tested (r : Annuli) (c : ContDiffBump (0:Plane)) (v : C(r.Inner,ℂ))
    (V : Set Plane) (field pot : Square) : Prop :=
  ∀ φ : Smooth, ∀ hφ : tsupport φ ⊆ V, ⟪value (Ptest φ),field⟫ + ⟪pot,value φ⟫ =
      weakSource ((down c).adj _) (inward V r) v (ofSmooth φ hφ)

theorem away (r : Annuli) (c : ContDiffBump (0:Plane))
    (h0 : r.a = 0) (hc : c.rOut < r.b) (v : C(r.Inner,ℂ))
    (field pot : Square) (h : Tested r c v V field pot)
    (op : IsOpen V) (pos : ∀ x ∈ V, 0 < R+x 1)
    (he : ⇑pot =ᵐ[volume.restrict V] force n R field) :
    ∃ w : Wave 2, ContDiffOn ℝ (↑(⊤:ℕ∞)) w (V ∩ {x | r.b < ‖x‖}) ∧
      ⇑field =ᵐ[volume.restrict (V ∩ {x | r.b < ‖x‖})] w := by
  have ho : IsOpen (V ∩ {x | r.b < ‖x‖}) := op.inter (isOpen_lt continuous_const continuous_norm)
  refine meridian_regular (g := 0) ho n (fun x hx => pos x hx.1)
    (ae_restrict_of_ae_restrict_of_subset inter_subset_left he) ?_
  intro φ hφ
  have hv := hφ.trans inter_subset_left
  have hk := (compact_annulus c.rIn c.rOut).measurableSet
  have hφ' : ⇑(restrictValue V (ofSmooth φ hv)) =ᵐ[volume.restrict (annulus c.rIn c.rOut)]
      ⇑(restrictValue V 0) := by
    rw [map_zero]
    filter_upwards [ae_restrict_of_ae (value_ae φ),ae_restrict_mem hk,
      ae_restrict_of_ae (Lp.coeFn_zero ℂ 2 (volume : Measure Plane))] with x h1 h2 h3
    have hx : x ∉ tsupport ⇑φ := fun hx => (not_lt_of_ge (le_trans h2.2 hc.le)) (hφ hx).2
    exact h1.trans ((image_eq_zero_of_notMem_tsupport hx).trans h3.symm)
  rw [h φ hv,match_continuous r c h0 hc v _ _ hφ',map_zero,map_zero,inner_zero_left]

theorem across (r : Annuli) (c : ContDiffBump (0:Plane))
    (h0 : r.a = 0) (hc : c.rOut < r.b) (v : C(r.Inner,ℂ))
    (field pot : Square) (h : Tested r c v V field pot)
    (op : IsOpen V) (pos : ∀ x ∈ V, 0 < R+x 1)
    (he : ⇑pot =ᵐ[volume.restrict V] force n R field)
    (g : Smooth) (hg : ∀ z : r.Inner, v z = g z.val) :
    ∃ w : Wave 2, ContDiffOn ℝ (↑(⊤:ℕ∞)) w V ∧ ⇑field =ᵐ[volume.restrict V] w := by
  have h1 : (down c).Away (annulus r.a r.b) := by
    intro y hy
    refine ⟨0,down_outside c ?_⟩
    rw [dist_zero_right]
    apply hc.trans
    exact lt_of_not_ge (fun h => hy ⟨h0.trans_le (norm_nonneg y),h⟩)
  refine meridian_regular (g := (down c).source g) op n pos he ?_
  intro φ hφ
  rw [h φ hφ]
  exact source_pair (down c) (compact_annulus _ _) h1 g v hg φ hφ

end Rotating.Energy.Interior
#print axioms Rotating.Energy.Interior.away
#print axioms Rotating.Energy.Interior.across
