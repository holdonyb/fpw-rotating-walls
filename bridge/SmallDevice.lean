import PlanarField

noncomputable section
namespace FPW.CenterParameters
open Filter Set Metric Topology ModeBanach RegularInput
variable {ρ : Density} {S : Space → RegularInput.V → Field}

theorem select_small {U : Space → Prop} (hU : ∀ᶠ g in 𝓝 (0:Space), U g)
    (hσ : ∀ g v, S g v = sigma g (WallDiagonal.outer (ρ g v)) (WallDiagonal.inner (ρ g v)))
    (hρ : AnalyticAt ℝ ρ 0) (hi : InnerCondition ρ) (hr : Rotates ρ)
    (hzero : S 0 (base (4*A)) = 0)
    (hdir : WallSolution.PhysicalDirections L b C d R s
      (nominal S 1 1).u (base (4*A))) :
    ∃ rg r δ ε, let w := smallerShape ((nominal S rg 1).withResidual hL d r δ) ε; Selected w ∧ Transverse w ∧ ∀ g ∈ ball (0:Space) w.gRadius, U g := by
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
    (((show Tendsto Prod.fst (𝓝 ((0:Space),w.v₀)) (𝓝 (0:Space)) from continuous_fst.tendsto _).eventually (eventually_good.and hU)).and (ht.and (hcy.mono fun _ hv => hv.1)))
  have hc' : Coordinates (shrink W η) := ⟨hc.incident,hc.base_input,hc.orbit⟩
  obtain ⟨ε,he⟩ := choose_layers (w := shrink W η) (shrink_laws hw hη) hc'
    transfer hΦ hz hd hs (returnDensity_analytic WallDiagonal.outer hρ)
    (returnDensity_analytic WallDiagonal.inner hρ)
    (fun g _ v _ x _ => congrFun (hσ g v) x)
  have H (g) (hg : g ∈ ball (0:Space) (min (min r η) ε)) : GoodShape g ∧ U g := by
    have hd : dist g 0 < η :=
      (mem_ball.mp hg).trans_le ((min_le_left _ _).trans (min_le_right _ _))
    exact (hfit (show (g,w.v₀) ∈ ball ((0:Space),w.v₀) η by
      rw [mem_ball,Prod.dist_eq,dist_self]; exact max_lt hd hη)).1
  refine ⟨rg,min r η,min δ η,ε,he,?_,fun g hg => (H g hg).2⟩
  intro g hg
  change g ∈ ball (0:Space) (min (min r η) ε) at hg
  have hg' : dist g 0 < η :=
    (mem_ball.mp hg).trans_le ((min_le_left _ _).trans (min_le_right _ _))
  refine ⟨(H g hg).1,?_⟩
  intro v hv
  change v ∈ ball W.v₀ (min δ η) at hv
  exact (hfit (show (g,v) ∈ ball ((0:Space),w.v₀) η by
    rw [mem_ball,Prod.dist_eq]
    exact max_lt hg' ((mem_ball.mp hv).trans_le (min_le_right _ _)))).2

theorem actual_small {U : Space → Prop} (hU : ∀ᶠ g in 𝓝 (0:Space), U g) : ∃ rg r δ ε, Selected (chosenWall rg r δ ε) ∧
    Transverse (chosenWall rg r δ ε) ∧ ∀ g ∈ ball (0:Space) (chosenWall rg r δ ε).gRadius, U g := by
  have hD : b < 4*A := by linarith only [hb,h2bA]
  have haD : a < 4*A := hab.trans hD
  exact select_small hU (ρ := WallObservation.density (4*A) hs) (S := centerField _)
    (fun _ _ => rfl) (WallObservation.density_analytic haD hs)
    (CenterRotation.eventually_inner_zero haD hL.le hs)
    (CenterRotation.eventually_ρ_rotate haD hL.le hs)
    (WallObservation.solution_zero hD hs) (WallObservation.directions hD hs)

end FPW.CenterParameters

namespace Rotating.PlanarLift.Device
open Filter Topology FPW.ModeBanach FPW.RegularInput FPW.CenterParameters

theorem choose_small {U : Space → Prop} (hU : ∀ᶠ g in 𝓝 (0:Space), U g) (m₀ : ℕ) :
    ∃ e : Device, e.Ready ∧ U e.g ∧ m₀ < e.M ∧ Transverse e.w ∧ (e.w.du (e.g,e.v) 1 e.w.L).re ≠ 0 ∧ e.w.Cylinder (e.g,e.v) := by
  obtain ⟨rg,r,δ,ε,⟨hw,hc,P,h⟩,ht,hs⟩ := actual_small hU
  obtain ⟨m,hm,hM⟩ := (h.and (eventually_gt_atTop m₀)).exists
  obtain ⟨n,⟨hu,hr,ha,g,hg,v,hv,hv'⟩,hN⟩ := (hm.and (eventually_gt_atTop 0)).exists
  exact ⟨⟨rg,r,δ,ε,m,n,P m n,g,v⟩,⟨hw,hc,lt_of_le_of_lt (Nat.zero_le m₀) hM,hN,hu,hr,ha,hg,hv,hv'⟩,hs g hg,hM,ht,(ht g hg).2 v hv⟩

theorem small_device {U : Space → Prop} (hU : ∀ᶠ g in 𝓝 (0:Space), U g) (m₀ : ℕ) :
    ∃ (e : Device) (z : ℂ), e.Ready ∧ U e.g ∧ m₀ < e.M ∧ e.PhysicalBase z ∧
    (e.w.du (e.g,e.v) 1 e.w.L).re ≠ 0 ∧
    ((∀ n : ℕ, ∀ hn : 3 ≤ n+1, e.Matched hn) → answer) := by
  obtain ⟨e,hr,hg,hm,ht,hd,hcy⟩ := choose_small hU m₀
  obtain ⟨z,hz⟩ := e.physical_base hr ht
  exact ⟨e,z,hr,hg,hm,hz,hd,fun hm => e.conditional_answer hr
    (fun n hn => e.attached_of_match hr hd hcy (hm n hn))⟩

end Rotating.PlanarLift.Device
#print axioms Rotating.PlanarLift.Device.small_device
