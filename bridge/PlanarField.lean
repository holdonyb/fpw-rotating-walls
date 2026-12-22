import PlanarMatch

noncomputable section
namespace Rotating.PlanarLift.Device
open FPW FPW.ModeBanach FPW.CenterParameters FPW.RegularInput
open Filter Topology Metric Set

variable (e : Device)

/-- One complex normalization works on the whole shape neighborhood. -/
def PhysicalBase (z : ℂ) : Prop :=
  z ≠ 0 ∧ ∀ᶠ g in 𝓝 e.g, (∃ φ, Marked g φ) ∧
    (∃! u, e.linked g u) ∧ (∃ u ∈ ball e.w.v₀ e.w.vRadius, e.linked g u) ∧
    ∀ φ, Marked g φ → ∀ u ∈ ball e.w.v₀ e.w.vRadius, e.linked g u →
    ∃ S F : Field, Solution 1 1 (shapeDomain φ a ∪ microArray e.M e.N) S F ∧
      EqOn (FPW.total 1 1 S) (z • e.w.total (g,u)) (closedBall (0:ℂ) (2*A)) ∧
      (∀ x ∈ Ioc 0 T, ∀ θ, point g x θ ∈ FPW.exterior (shapeDomain φ a ∪ microArray e.M e.N)) ∧
      ∀ x ∈ Icc 0 T, ∀ θ, FPW.total 1 1 S (point g x θ) = z * e.w.U (g,u) x θ

set_option maxHeartbeats 1200000 in
theorem physical_base (hr : e.Ready) (ht : Transverse e.w) : ∃ z, e.PhysicalBase z := by
  obtain ⟨hw,_,_,_,_,hring,⟨m⟩,hg,_,_,_,_,_,hsol,_⟩ := hr
  refine ⟨m.gain,m.nonzero,?_⟩
  filter_upwards [isOpen_ball.mem_nhds hg,hsol] with g hg' hlink
  obtain ⟨v,hv,he',hu'⟩ := hlink
  refine ⟨(ht g hg').1.marked,⟨v,he',hu'⟩,⟨v,hv,he'⟩,?_⟩
  intro φ hφ u hu he
  let ρ := WallObservation.density (4*A) hs g u
  let H := shapeDomain φ a
  let D := microArray e.M e.N
  let y := m.p₀ + m.gain • e.P g u
  let S := m.gain • e.w.σ g u + m.W y
  have hc : Radiator 1 H (e.w.σ g u) (CenterParameters.far g (WallDiagonal.outer ρ) (WallDiagonal.inner ρ)) :=
    hφ.radiator _ _
  obtain ⟨G,hG⟩ := m.outgoing y
  have hb : Bornology.IsBounded H :=
    (isBounded_ball (x := (0:ℂ)) (r := 2*A)).subset (subset_closure.trans hφ.inner_bound)
  have hS := (hc.smul m.gain).add hG hb (microArray_bounded e.M e.N)
  have eq : EqOn (FPW.total 1 1 S) (m.gain • e.w.total (g,u)) (closedBall (0:ℂ) (2*A)) := by
    intro x hx
    have heq : m.gain * e.w.J u x = planeWave 1 1 x + m.W y x := m.feedback he hx
    change planeWave 1 1 x + (m.gain * e.w.σ g u x + m.W y x) =
      m.gain * (e.w.J u x + e.w.σ g u x)
    rw [mul_add,heq]
    ring
  refine ⟨S,_,hS.solution (norm_one : ‖(1:ℂ)‖ = 1) ?_,eq,?_,?_⟩
  · intro x hx
    change FPW.total 1 1 S x = 0
    rcases frontier_union_subset H D hx with hx|hx
    · have hbd := hφ.inner_bound (frontier_subset_closure hx.1)
      rw [eq (ball_subset_closedBall hbd)]
      have hx0 : x ∈ frontier (shapeDomain φ a) := hx.1
      rw [hφ.inner_frontier] at hx0
      obtain ⟨θ,rfl⟩ := hx0
      change m.gain * (e.w.J u (e.w.inner g θ) + e.w.σ g u (e.w.inner g θ)) = 0
      rw [hw.inner_trace _ (ball_subset_closedBall hg') _ hu θ,mul_zero]
    · have hmt : m.W y x = -(planeWave 1 1 x + m.gain * e.w.σ g u x) :=
        m.micro_trace (ball_subset_closedBall hg') hu x hx.2
      change planeWave 1 1 x + (m.gain * e.w.σ g u x + m.W y x) = 0
      rw [hmt]
      ring
  · intro x hx θ
    have hcl : closure D ⊆ ⋃ j : Fin e.N, microClosedDisk e.M j := by
      apply closure_minimal _ (isClosed_iUnion_of_finite fun j => isClosed_closedBall)
      exact iUnion_mono fun _ => ball_subset_closedBall
    change point g x θ ∉ closure (H ∪ D)
    rw [closure_union]
    rintro (h|h)
    · exact hφ.exterior hx θ h
    · obtain ⟨j,hj⟩ := mem_iUnion.mp (hcl h)
      exact disjoint_left.mp (hring.center_disjoint j) hj
        (ball_subset_closedBall (ball_subset_ball (by linarith only [hA] : A ≤ 2*A)
          (hφ.good.point_mem x (Ioc_subset_Icc_self hx) θ)))
  · intro x hx θ
    exact eq (ball_subset_closedBall (ball_subset_ball (by linarith only [hA] : A ≤ 2*A)
      (hφ.good.point_mem x hx θ)))

theorem physical_device : ∃ (e : Device) (z : ℂ), e.Ready ∧ e.PhysicalBase z ∧
    (e.w.du (e.g,e.v) 1 e.w.L).re ≠ 0 ∧
    ((∀ n : ℕ, ∀ hn : 3 ≤ n+1, e.Matched hn) → answer) := by
  obtain ⟨e,hr,ht,hd,hcy⟩ := exists_good
  obtain ⟨z,hz⟩ := e.physical_base hr ht
  exact ⟨e,z,hr,hz,hd,fun hm => e.conditional_answer hr
    (fun n hn => e.attached_of_match hr hd hcy (hm n hn))⟩

end Rotating.PlanarLift.Device
#print axioms Rotating.PlanarLift.Device.physical_device
