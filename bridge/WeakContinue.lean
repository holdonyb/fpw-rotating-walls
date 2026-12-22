import Mollify
import PlaneTransfer

noncomputable section
namespace Rotating.Energy.Regular
open Set MeasureTheory Filter Topology Metric PlaneTransfer
open scoped RealInnerProductSpace ComplexConjugate
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096
variable {Ω : Set Plane}

theorem continue_ball (x : Plane) (r : ℝ) (f : Wave 2) (hc : ContDiff ℝ 2 f)
    (hp : ∀ y ∈ ball x r, lap f y + f y = 0) (z : Plane) (hz : z ∈ ball x r)
    (h : ∀ᶠ w in 𝓝 z, f w = 0) : ∀ w ∈ ball x r, f w = 0 := by
  have he : E ⁻¹' (ball x r) = ball (E.symm x) r := by
    ext y
    rw [mem_preimage,mem_ball,mem_ball,dist_eq_norm,dist_eq_norm,← norm_E (y-E.symm x),
      map_sub,E.apply_symm_apply]
  have hd := pull_eqn hc.contDiffOn hp
  rw [he] at hd
  have ht : Tendsto E (𝓝 (E.symm z)) (𝓝 z) := by
    simpa using E.continuous.tendsto (E.symm z)
  have hs (y : Plane) (hy : y ∈ ball x r) : E.symm y ∈ ball (E.symm x) r := by
    rwa [← he,mem_preimage,E.apply_symm_apply]
  have hn := FPW.PlanarUnique.continuation isOpen_ball (convex_ball _ _).isPreconnected hd
    ⟨_,hs z hz,ht.eventually h⟩
  exact fun y hy => by simpa using hn _ (hs y hy)

def zeros (u : H Ω) : Set Plane :=
  {x | ∃ V : Set Plane, IsOpen V ∧ x ∈ V ∧ ∀ᶠ i in atTop, ∀ z ∈ V, moll u i z = 0}

theorem buffer {x y : Plane} {r : ℝ} {i : ℕ} (hy : y ∈ ball x (r/2))
    (hi : (bump i).rOut < r/2) : closedBall y (bump i).rOut ⊆ ball x r := by
  intro z hz
  rw [mem_ball]
  linarith [mem_ball.mp hy,mem_closedBall.mp hz,dist_triangle z y x]

theorem propagate (ho : IsOpen Ω) (hc : IsPreconnected Ω) (u : H Ω) (hu : helm Ω u = 0)
    {S : Set Plane} (hs : MeasurableSet S) (hz : ∀ᵐ x ∂volume.restrict S, restrictValue Ω u x = 0)
    (hne : (Ω ∩ interior S).Nonempty) : Ω ⊆ zeros u := by
  have hop : IsOpen (zeros u) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨V,hV,hx,h⟩
    exact mem_of_superset (hV.mem_nhds hx) (fun _ hy => ⟨V,hV,hy,h⟩)
  refine hc.subset_of_closure_inter_subset hop ?_ ?_
  · obtain ⟨x,hx,he⟩ := hne
    obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp he)
    refine ⟨x,hx,ball x (r/2),isOpen_ball,mem_ball_self (half_pos hr),?_⟩
    filter_upwards [shrinks.eventually (gt_mem_nhds (half_pos hr))] with i hi
    exact fun y hy => zero u hs hz i y ((buffer hy hi).trans hb)
  rintro x ⟨hx,hΩ⟩
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp ho x hΩ
  obtain ⟨z,⟨V,hV,hz',hv⟩,hxy⟩ := Metric.mem_closure_iff.mp hx (r/2) (half_pos hr)
  refine ⟨ball x (r/2),isOpen_ball,mem_ball_self (half_pos hr),?_⟩
  filter_upwards [shrinks.eventually (gt_mem_nhds (half_pos hr)),hv] with i hi hi'
  exact continue_ball x (r/2) _ (smooth_moll u i)
    (fun y hy => equation u hu i y ((buffer hy hi).trans hb))
    z (mem_ball.mpr (by rwa [dist_comm])) (mem_of_superset (hV.mem_nhds hz') hi')

theorem weak_continue (ho : IsOpen Ω) (hc : IsPreconnected Ω) (u : H Ω) (hu : helm Ω u = 0)
    {S : Set Plane} (hs : MeasurableSet S) (hz : ∀ᵐ x ∂volume.restrict S, restrictValue Ω u x = 0)
    (hne : (Ω ∩ interior S).Nonempty) : u = 0 := by
  have hh := propagate ho hc u hu hs hz hne
  have he : ∀ᵐ x ∂volume, x ∈ Ω → restrictValue Ω u x = 0 := by
    filter_upwards [converge u] with x hx
    intro h
    obtain ⟨V,_,hx',hV⟩ := hh h
    have h' : (fun i => moll u i x) =ᶠ[atTop] fun _ => 0 := hV.mono fun _ hi => hi x hx'
    have hd := tendsto_nhds_unique (hx.congr' h') tendsto_const_nhds
    change conj (restrictValue Ω u x) = 0 at hd
    exact (map_eq_zero_iff _ (starRingEnd ℂ).injective).mp hd
  have hv (v : H Ω) : ⟪restrictValue Ω u,restrictValue Ω v⟫ = 0 := by
    refine graph_induction (p := fun w => ⟪restrictValue Ω u,restrictValue Ω w⟫ = 0)
      (isClosed_eq (by fun_prop) continuous_const) ?_ v
    intro f hf
    change ⟪restrictValue Ω u,value f⟫ = 0
    rw [L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [he,Mask.value_ae f] with x hx hx'
    rw [Pi.zero_apply]
    by_cases hy : x ∈ Ω
    · rw [hx hy,inner_zero_left]
    rw [hx',image_eq_zero_of_notMem_tsupport (mt (@hf x) hy),inner_zero_right]
  apply value_injective
  rw [map_zero]
  exact inner_self_eq_zero.mp (hv u)

end Rotating.Energy.Regular
#print axioms Rotating.Energy.Regular.weak_continue
