import MoveForm
noncomputable section
namespace Rotating.Energy.Coordinates
open Set Filter Topology Metric MeasureTheory Shell Weak Mask
open scoped RealInnerProductSpace ENNReal
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 65000
set_option synthInstance.maxSize 4096

open scoped ComplexConjugate

variable {Ω : Set Plane} {K : Set Plane} {A : ℝ} {u v : H Ω}

def Same (A : ℝ) (u v : H Ω) :=
  ∀ᵐ x, A < ‖x‖ → restrictValue Ω u x = restrictValue Ω v x

theorem Same.grad (h : Same A u v) (i : Fin 2) :
    ∀ᵐ x, A < ‖x‖ → derivative Ω i u x = derivative Ω i v x := by
  let Z := {x : Plane | A < ‖x‖}
  have op : IsOpen Z := isOpen_lt continuous_const continuous_norm
  have hv : ⇑(restrictValue Ω (u-v)) =ᵐ[volume.restrict Z] (0 : Wave 2) := by
    rw [map_sub]
    apply (ae_restrict_iff' op.measurableSet).mpr
    filter_upwards [h,Lp.coeFn_sub (restrictValue Ω u) (restrictValue Ω v)] with x he hs hx
    rw [hs,Pi.sub_apply,he hx,sub_self]; rfl
  have hg := gradient_on (u-v) op contDiffOn_const hv i
  rw [map_sub] at hg
  filter_upwards [hg,Lp.coeFn_sub (derivative Ω i u) (derivative Ω i v)] with x he hs hx
  have he' := he hx
  rw [hs,Pi.sub_apply] at he'
  exact sub_eq_zero.mp (by simpa [partialD] using he')

theorem Same.record (h : Same A u v) (hk : IsCompact K)
    (hr : ∀ x ∈ K, A < ‖x‖) :
    (data Ω hk).val u = (data Ω hk).val v ∧ (data Ω hk).dx u = (data Ω hk).dx v ∧
      (data Ω hk).dy u = (data Ω hk).dy v := by
  have aux {f g : Square} (he : ∀ᵐ x, A < ‖x‖ → f x = g x) : read hk f = read hk g := by
    apply Lp.ext
    filter_upwards [take1_eq hk f,take1_eq hk g,lift_ae hk he] with x h1 h2 h3
    exact h1.trans ((h3 (hr x x.property)).trans h2.symm)
  exact ⟨aux h,aux (h.grad 0),aux (h.grad 1)⟩

theorem Same.out [CompactSpace K] (h : Same A u v) (hk : IsCompact K)
    (hr : ∀ x ∈ K, A < ‖x‖) (c : Coeff K) :
    comm c (data Ω hk) u = comm c (data Ω hk) v := by
  obtain ⟨h1,h2,h3⟩ := h.record hk hr
  apply Lp.ext
  filter_upwards [comm_ae c (data Ω hk) u,comm_ae c (data Ω hk) v] with x he hf
  rw [he,hf,h1,h2,h3]

theorem Same.load [CompactSpace K] (h : Same A u v) (hk : IsCompact K)
    (c : Coeff K) (hc : ∀ x : K, ‖x.val‖ ≤ A → c.lap x = 0 ∧ c.x x = 0 ∧ c.y x = 0)
    (w : C(K,ℂ)) :
    weakSource c (tests Ω hk) w u = weakSource c (tests Ω hk) w v := by
  rw [weak_action,weak_action]
  congr 1
  apply integral_congr_ae
  filter_upwards [test_ae Ω hk u,test_ae Ω hk v,lift_ae hk h,lift_ae hk (h.grad 0),
    lift_ae hk (h.grad 1)] with x he hf h1 h2 h3
  by_cases hx : A < ‖x.val‖
  · rw [he.1,he.2.1,he.2.2,hf.1,hf.2.1,hf.2.2,h1 hx,h2 hx,h3 hx]
  obtain ⟨ht,ht',ht''⟩ := hc x (le_of_not_gt hx)
  simp only [ht,ht',ht'',zero_mul]

theorem down_null (c : ContDiffBump (0:Plane)) (x : K) (h : ‖x.val‖ < c.rIn) :
    ((down c).adj K).lap x = 0 ∧ ((down c).adj K).x x = 0 ∧ ((down c).adj K).y x = 0 := by
  have he : (down c).wave =ᶠ[𝓝 x.val] (fun _ => 1) := by
    filter_upwards [down_inside c (x := x.val) (by rw [dist_zero_right];exact h)] with z hz
    rw [wave,hz,Complex.ofReal_one]
  have hd (i : Fin 2) : partialD i (down c).wave =ᶠ[𝓝 x.val] fun _ => 0 := by
    filter_upwards [he.eventuallyEq_nhds] with y hy
    simp [partialD,hy.fderiv_eq]
  have hl : lap (down c).wave x.val = 0 := by
    change ∑ i, partialD i (partialD i (down c).wave) x.val = 0
    apply Finset.sum_eq_zero
    intro i _
    simp [partialD,(hd i).fderiv_eq]
  simp [adj,coef,hl,(hd 0).self_of_nhds,(hd 1).self_of_nhds]

end Rotating.Energy.Coordinates
#print axioms Rotating.Energy.Coordinates.Same.out
#print axioms Rotating.Energy.Coordinates.Same.load
#print axioms Rotating.Energy.Coordinates.down_null
