import PlanarLift

noncomputable section
namespace FPW.RegularInput
open Set Filter Metric ModeBanach WallSolution WallProjection
open scoped Topology

def Transverse (w : WallProblem V) : Prop :=
  ∀ g ∈ ball (0:Space) w.gRadius, CenterParameters.GoodShape g ∧ ∀ v ∈ ball w.v₀ w.vRadius,
    (w.du (g,v) 1 w.L).re ≠ 0 ∧ w.Cylinder (g,v)

def shrink (w : WallProblem V) (r : ℝ) :=
  { smallerShape w r with vRadius := min w.vRadius r }

theorem shrink_laws {w : WallProblem V} (hw : w.LocalLaws) {r : ℝ} (hr : 0 < r) :
    (shrink w r).LocalLaws := by
  have h := smallerShape_laws hw hr
  have sub : ball w.v₀ (min w.vRadius r) ⊆ ball w.v₀ w.vRadius :=
    ball_subset_ball (min_le_left _ _)
  exact ⟨h.a_pos,h.ab,h.bA,h.L_pos,h.regularity,h.g_pos,lt_min hw.v_pos hr,
    h.rot_zero,fun v hv => h.covariance v (sub hv),
    fun g hg v hv => h.inner_trace g hg v (sub hv),
    fun g hg v hv => h.outer_trace g hg v (sub hv),
    fun g hg v hv => h.radiation g hg v (sub hv)⟩

theorem nearby {w : WallProblem V} (ha : 0 < w.a) (hab : w.a < w.b)
    (hL : 0 < w.L) (hb : w.a * Real.exp w.L = w.b) (hq : 4 ≤ w.s)
    (hj : besselJ1 w.b = 0) (hb₀ : w.BaseCollar)
    (hc : w.LocalCylinder) (hr : w.OuterData) :
    ∀ᶠ p in 𝓝 ((0:Space),w.v₀), (w.du p 1 w.L).re ≠ 0 := by
  unfold WallProblem.LocalCylinder at hc
  obtain ⟨z,hz,he,hz'⟩ := hr
  have hm : ∀ᶠ p in 𝓝 ((0:Space),w.v₀), w.Data p (z p) := by
    filter_upwards [hc,he] with p hp hp'
    exact ⟨hp.1,fun t => (w.inner_value hL hq p t).trans (hp.2.2 t),hp.2.1,hp'⟩
  obtain ⟨h1,h2⟩ := w.packed_analyticAt hL hq hz hz' hm
  have hne : (w.du (0,w.v₀) 1 w.L).re ≠ 0 := by
    rw [w.base_slope ha hab hL hb hq hb₀ hc.self_of_nhds.1,Complex.ofReal_re]
    exact mul_ne_zero (ha.trans hab).ne' (besselJ1_simple (ha.trans hab) hj)
  let q := w.s-1
  have eq : w.s = q+1 := by unfold q;omega
  rw [eq] at h2
  exact velocity_near hL (show 1 ≤ q by omega) h1 h2 hne

end FPW.RegularInput
namespace FPW.CenterParameters
open Filter Set Metric Topology ModeBanach RegularInput
variable {ρ : Density} {S : Space → RegularInput.V → Field}

theorem choose_transverse
    (hσ : ∀ g v, S g v = sigma g (WallDiagonal.outer (ρ g v)) (WallDiagonal.inner (ρ g v)))
    (hρ : AnalyticAt ℝ ρ 0) (hi : InnerCondition ρ) (hr : Rotates ρ)
    (hzero : S 0 (base (4*A)) = 0)
    (hdir : WallSolution.PhysicalDirections L b C d R s
      (nominal S 1 1).u (base (4*A))) :
    ∃ rg r δ ε, let w := smallerShape ((nominal S rg 1).withResidual hL d r δ) ε; Selected w ∧ Transverse w := by
  obtain ⟨rg, _, hp⟩ := nominal_physical hσ hr
  let w := nominal S rg 1
  have hobs : w.OuterData := outerData w ρ hρ rfl rfl rfl rfl hσ
  have hbase : w.BaseCollar := nominal_base rg 1 hzero
  have hcy : w.LocalCylinder := nominal_localCylinder rg 1 hσ hi
  obtain ⟨r, δ, _, _, hw, hΦ, hz, hd⟩ :=
    w.withResidual_bessel transfer (hp 1 one_pos) gap_eq hs jb hbase hcy hobs hdir
  let W := w.withResidual hL d r δ
  have hc : Coordinates W := ⟨rfl,rfl,rfl⟩
  have ht := nearby hw.a_pos hw.ab hL gap_eq hs jb hbase hcy hobs
  obtain ⟨η,hη,hfit⟩ := nhds_basis_ball.eventually_iff.mp
    (((show Tendsto Prod.fst (𝓝 ((0:Space),w.v₀)) (𝓝 (0:Space)) from continuous_fst.tendsto _).eventually eventually_good).and (ht.and (hcy.mono fun _ hv => hv.1)))
  have hc' : Coordinates (shrink W η) := ⟨hc.incident,hc.base_input,hc.orbit⟩
  obtain ⟨ε,he⟩ := choose_layers (w := shrink W η) (shrink_laws hw hη) hc'
    transfer hΦ hz hd hs (returnDensity_analytic WallDiagonal.outer hρ)
    (returnDensity_analytic WallDiagonal.inner hρ)
    (fun g _ v _ x _ => congrFun (hσ g v) x)
  refine ⟨rg,min r η,min δ η,ε,he,?_⟩
  intro g hg
  change g ∈ ball (0:Space) (min (min r η) ε) at hg
  have hg' : dist g 0 < η :=
    (mem_ball.mp hg).trans_le ((min_le_left _ _).trans (min_le_right _ _))
  refine ⟨(hfit (show (g,w.v₀) ∈ ball ((0:Space),w.v₀) η by
    rw [mem_ball,Prod.dist_eq,dist_self]; exact max_lt hg' hη)).1,?_⟩
  intro v hv
  change v ∈ ball W.v₀ (min δ η) at hv
  exact (hfit (show (g,v) ∈ ball ((0:Space),w.v₀) η by
    rw [mem_ball,Prod.dist_eq]
    exact max_lt hg' ((mem_ball.mp hv).trans_le (min_le_right _ _)))).2

theorem actual_transverse : ∃ rg r δ ε, Selected (chosenWall rg r δ ε) ∧ Transverse (chosenWall rg r δ ε) := by
  have hD : b < 4*A := by linarith only [hb,h2bA]
  have haD : a < 4*A := hab.trans hD
  exact choose_transverse (ρ := WallObservation.density (4*A) hs) (S := centerField _)
    (fun _ _ => rfl) (WallObservation.density_analytic haD hs)
    (CenterRotation.eventually_inner_zero haD hL.le hs)
    (CenterRotation.eventually_ρ_rotate haD hL.le hs)
    (WallObservation.solution_zero hD hs) (WallObservation.directions hD hs)

end FPW.CenterParameters

namespace Rotating.PlanarLift.Device
open Filter FPW.RegularInput FPW.CenterParameters

theorem exists_good : ∃ e : Device, e.Ready ∧ Transverse e.w ∧ (e.w.du (e.g,e.v) 1 e.w.L).re ≠ 0 ∧ e.w.Cylinder (e.g,e.v) := by
  obtain ⟨rg,r,δ,ε,⟨hw,hc,P,h⟩,ht⟩ := actual_transverse
  obtain ⟨m,hm,hM⟩ := (h.and (eventually_gt_atTop 0)).exists
  obtain ⟨n,⟨hu,hr,ha,g,hg,v,hv,hv'⟩,hN⟩ := (hm.and (eventually_gt_atTop 0)).exists
  exact ⟨⟨rg,r,δ,ε,m,n,P m n,g,v⟩,⟨hw,hc,hM,hN,hu,hr,ha,hg,hv,hv'⟩,ht,(ht g hg).2 v hv⟩

theorem exists_transverse : ∃ e : Device, e.Ready ∧ (e.w.du (e.g,e.v) 1 e.w.L).re ≠ 0 ∧ e.w.Cylinder (e.g,e.v) := by
  obtain ⟨e,hr,_,h⟩ := exists_good
  exact ⟨e,hr,h⟩

end Rotating.PlanarLift.Device
#print axioms Rotating.PlanarLift.Device.exists_transverse
