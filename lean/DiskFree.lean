import MaskSource
noncomputable section
namespace Rotating.Energy
open Set MeasureTheory Metric Filter Topology SchwartzMap Weak
open scoped RealInnerProductSpace
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096

theorem nearby_lap {u v : Wave 2} {x : Plane} (he : u =ᶠ[𝓝 x] v) :
    lap u x = lap v x := by
  apply Finset.sum_congr rfl
  intro i _
  have h : partialD i u =ᶠ[𝓝 x] partialD i v := by
    filter_upwards [he.eventuallyEq_nhds] with y hy
    rw [partialD,partialD,hy.fderiv_eq]
  change fderiv ℝ (partialD i u) x _ = fderiv ℝ (partialD i v) x _
  rw [h.fderiv_eq]

theorem free_on_disk (f : Smooth) (hf : HasCompactSupport f) (R : ℝ) :
    ∃ g : Smooth, ∀ x ∈ ball (0 : Plane) R,
      g x = freeField f x ∧ Ptest g x = f x := by
  let r := |R|+1
  let c : ContDiffBump (0 : Plane) := ⟨r,r+1,by unfold r; positivity,by linarith⟩
  have hh : ContDiff ℝ (↑(⊤ : ℕ∞)) (freeField f) :=
    hf.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℂ)
      (green_local (by decide : 2 ≤ 2)) (f.smooth ⊤)
  have hs : HasCompactSupport ((c : Plane → ℝ) • freeField f) :=
    c.hasCompactSupport.smul_right
  let g := hs.toSchwartzMap (c.contDiff.smul hh)
  refine ⟨g,?_⟩
  intro x hx
  have hc : x ∈ ball (0 : Plane) c.rIn :=
    ball_subset_ball (by change R ≤ |R|+1; linarith [le_abs_self R]) hx
  have he : ⇑g =ᶠ[𝓝 x] freeField f := by
    filter_upwards [c.eventuallyEq_one_of_mem_ball hc] with y hy
    change c y • freeField f y = _
    rw [hy,Pi.one_apply,one_smul]
  refine ⟨he.eq_of_nhds,?_⟩
  rw [Ptest_apply,nearby_lap he,he.eq_of_nhds]
  exact free_equation (by decide) (f.smooth 2) hf x

variable {Ω V K : Set Plane}

theorem test_match (f g : Smooth) (h : EqOn f g V) (v : H V) :
    ⟪value f,restrictValue V v⟫ = ⟪value g,restrictValue V v⟫ := by
  refine graph_induction (p := fun w => ⟪value f,restrictValue V w⟫ =
    ⟪value g,restrictValue V w⟫) (isClosed_eq (by fun_prop) (by fun_prop)) ?_ v
  intro z hz
  change ⟪value f,value z⟫ = ⟪value g,value z⟫
  rw [square_pair,square_pair]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ V
  · rw [h hx]
  rw [image_eq_zero_of_notMem_tsupport (mt (@hz x) hx),inner_zero_right,inner_zero_right]

namespace Mask
variable (m : Mask)

theorem free_weak (f g : Smooth) (hs : tsupport m.a ⊆ V)
    (hp : EqOn (Ptest g) f V) (hone : EqOn m.a (fun _ => 1) (tsupport f))
    (v : H V) :
    helm V (ofSmooth (m.act g) (m.acts_on (inter_subset_right.trans hs) g (subset_univ _))) v =
      ⟪value f,restrictValue V v⟫ + m.bracket univ V (ofSmooth g (subset_univ _)) v := by
  let h : (univ : Set Plane) ∩ tsupport m.a ⊆ V := inter_subset_right.trans hs
  let k : V ∩ tsupport m.a ⊆ univ := subset_univ _
  have he := m.weak_product h k (ofSmooth g (subset_univ _)) v
  rw [cut_smooth,smooth_weak g,cut_val,← symmetric,← act_value] at he
  refine he.trans (congrArg (· + _) (test_match _ _ ?_ v))
  intro x hx
  rw [act_apply,hp hx]
  by_cases ht : x ∈ tsupport f
  · rw [hone ht,one_smul]
  rw [image_eq_zero_of_notMem_tsupport ht,smul_zero]

end Mask
end Rotating.Energy
#print axioms Rotating.Energy.free_on_disk
#print axioms Rotating.Energy.Mask.free_weak
