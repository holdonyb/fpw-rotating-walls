import PlanarArray
import TraceMatch

noncomputable section
namespace Rotating.PlanarLift
open FPW FPW.ModeBanach FPW.HankelArray FPW.RegularInput FPW.CenterParameters
open Filter Topology Metric Solid

/-- One fixed finite choice. In particular M, N, g and v are chosen
before the dimension or the radius of revolution. -/
structure Device where
  rg : ℝ
  radius : ℝ
  δ : ℝ
  ε : ℝ
  M : ℕ
  N : ℕ
  P : Space → V →L[ℝ] Traces N
  g : Space
  v : V

namespace Device
variable (e : Device)
def w := chosenWall e.rg e.radius e.δ e.ε
def linked (a : Space) (u : V) :=
  u = freeState e.w.A e.M e.N + fullK e.w.A e.M e.N (e.P a u)

def Ready : Prop :=
  e.w.LocalLaws ∧ Coordinates e.w ∧ 0 < e.M ∧ 0 < e.N ∧
  Usable e.M e.w.A e.N ∧ RingGeometry e.M (2*e.w.A) e.N ∧
  Nonempty (e.w.ArrayLaws e.M e.N (fullK e.w.A e.M e.N) e.P (freeState e.w.A e.M e.N)) ∧
  e.g ∈ ball (0:Space) e.w.gRadius ∧ e.v ∈ ball e.w.v₀ e.w.vRadius ∧
  traceBound e.w.s * ‖e.g‖ ≤ 1/8 ∧
  (e.w.a+e.w.b)*(traceBound e.w.s * ‖e.g‖) ≤ (e.w.b-e.w.a)/4 ∧
  e.linked e.g e.v ∧ e.w.Φ (e.g,e.v) = 0 ∧
  (∀ᶠ a in 𝓝 e.g, ∃ u ∈ ball e.w.v₀ e.w.vRadius, e.linked a u ∧ ∀ u', e.linked a u' → u' = u) ∧
  ∀ F : Space → Space, DifferentiableAt ℝ F e.g →
    (∀ᶠ a in 𝓝 e.g, ∀ u ∈ ball e.w.v₀ e.w.vRadius, e.linked a u → F a = e.w.Φ (a,u)) →
    F e.g = 0 ∧ ∃ D : Space ≃L[ℝ] Space, HasFDerivAt F D.toContinuousLinearMap e.g

theorem exists_ready : ∃ e : Device, e.Ready := by
  obtain ⟨rg,r,δ,ε,hw,hc,P,h⟩ := actual_centers
  obtain ⟨m,hm,hM⟩ := (h.and (eventually_gt_atTop 0)).exists
  obtain ⟨n,⟨hu,hr,ha,g,hg,v,hv,hv'⟩,hN⟩ := (hm.and (eventually_gt_atTop 0)).exists
  exact ⟨⟨rg,r,δ,ε,m,n,P m n,g,v⟩,hw,hc,hM,hN,hu,hr,ha,hg,hv,hv'⟩

/-- Remaining matching and PDE conditions. The shape derivative and the
finite-radius zero walls are conclusions, not fields of this definition. -/
def Attached {n : ℕ} (hn : 3 ≤ n+1) : Prop :=
  ∃ (r : Shell.Annuli) (j K : ℕ) (hL : 0 < e.w.L) (hj : 1 ≤ j) (c : ℝ)
    (v : Circle.Chart hL hj K) (q : Space × r.Turn → Inputs e.w.L)
    (p : ℝ → Space → ℝ → Circle.Chart hL hj K),
    j+1 = e.w.s ∧ c ≠ 0 ∧ (Circle.mean 1 (v.Ux e.w.L)).re ≠ 0 ∧
    AnalyticAt ℝ q (e.g,0,r.base) ∧ q (e.g,0,r.base) = (v.C,v.low,v.Z) ∧
    (∀ᶠ a in 𝓝 e.g, ∀ u ∈ ball e.w.v₀ e.w.vRadius, e.linked a u →
      observe hL hj K c (q (a,0,r.base)) = e.w.Φ (a,u)) ∧
    (∀ᶠ z : ℝ × Space in atTop ×ˢ 𝓝 e.g, ∀ᶠ t in 𝓝 (0:ℝ),
      let w := p z.1 z.2 t;
      q (rotate t z.2,t,r.physical hn z.1) = (w.C,w.low,w.Z) ∧
      ∀ θ, w.U e.w.L θ = (p z.1 z.2 0).U e.w.L (θ-t)) ∧
    ∀ᶠ z : ℝ × Space in atTop ×ˢ 𝓝 e.g, Realizes hn z.1 z.2 (p z.1 z.2 0)

set_option maxHeartbeats 1600000 in
theorem axial {n : ℕ} {hn : 3 ≤ n+1} (h : e.Ready) (hp : e.Attached hn) :
    collision 1 (axialDirection hn) := by
  obtain ⟨hw,_,_,_,_,_,_,_,_,small,_,_,_,_,test⟩ := h
  obtain ⟨r,j,K,hL,hj,c,v,q,p,hs,hc,hd,ha,he,identity,turn,phys⟩ := hp
  let F := fun a => observe hL hj K c (q (a,0,r.base))
  have hf : AnalyticAt ℝ F e.g := by
    have h1 := (observe_analytic hL hj K c (Orbits.readout v.column) v.valid).comp_of_eq ha he
    exact h1.comp (f := fun a => (a,(0:ℝ),r.base)) (analyticAt_id.prod analyticAt_const)
  obtain ⟨hz,D,hD⟩ := test F hf.differentiableAt identity
  have h0 : v.column.projected c = 0 := by
    unfold F at hz
    rw [he] at hz
    exact hz
  exact collision_of_charts r hn (by rw [hs];exact hw.regularity) hc e.g
    (by rw [hs];linarith) v h0 hd q ha he D hD p turn phys

theorem conditional_answer (h : e.Ready) (family : ∀ n : ℕ, ∀ hn : 3 ≤ n+1, e.Attached hn) :
    answer := by
  apply unit_axis_iff.mpr
  intro m hm
  cases m with
  | zero => omega
  | succ n => exact e.axial h (family n hm)

end Device
end Rotating.PlanarLift
#print axioms Rotating.PlanarLift.Device.exists_ready
#print axioms Rotating.PlanarLift.Device.conditional_answer
