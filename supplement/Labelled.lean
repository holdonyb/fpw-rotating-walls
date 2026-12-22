import CommonStatement
import Shared

/-! Pass labelled components through the physical charts and the finite-radius argument. -/
noncomputable section
namespace Rotating.Shape
open Set Filter Topology Metric FPW FPW.ModeBanach FPW.CenterParameters
open Energy Energy.Meridian Energy.PlaneTransfer Energy.ProfileCut
open scoped Real
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 76000
set_option synthInstance.maxSize 4096

open Spectral EndTrace
namespace Arena
variable {g : Space} {n K : ℕ} (e : Arena g n K)

open Solid
def Identifies (hn : 3 ≤ n+2) (R : ℝ) (u : Space) (p : ℝ → Chart K) : Prop :=
  (∀ᶠ t in 𝓝 (0:ℝ), e.inputs (rotate t u,t,e.r.physical hn R) = ((p t).C,(p t).low,(p t).Z) ∧
    ∀ θ, (p t).U L θ = (p 0).U L (θ-t)) ∧
  WithLabels e.l.N hn R u (p 0)

theorem identifies_at (hn : 3 ≤ n+2) (R : ℝ) (u : Space)
    (hl : ∀ᶠ z in 𝓝 ((u,0,e.r.physical hn R) : e.X), e.Live z)
    {w : Wave 2} (hw : e.site.Physical n R (center u)
      (e.f.field (center u,e.r.physical hn R)) (e.f.u (center u,e.r.physical hn R)).2 w) :
    ∃ p, e.Identifies hn R u p := by
  let k := e.r.physical hn R
  have h : e.Live (u,0,k) := hl.self_of_nhds
  have hs := State.smooth_total hw.state (e.site.op _) hw.smooth
  have ht : ∀ᶠ t in 𝓝 (0:ℝ), ∃ p : Chart K, e.inputs (e.spun u k t) = (p.C,p.low,p.Z) ∧
      ∀ θ, p.U L θ = e.c * w ((mainSurface u 0).P L (θ-t)) := by
    filter_upwards [(e.spun_near u k).eventually hl] with t h'
    exact rotate_chart h h' hw.state hs
  obtain ⟨p,hp⟩ := eventual_selection ht
  have h0 (θ : ℝ) : (p 0).U L θ = e.c * w ((mainSurface u 0).P L θ) := by
    simpa only [sub_zero] using hp.self_of_nhds.2 θ
  refine ⟨p,?_,e.l.retains_labels e.small (u := u) h.valid_shape hn hw e.nz (p 0) h0⟩
  filter_upwards [hp] with t h'
  exact ⟨h'.1,fun θ => (h'.2 θ).trans (h0 (θ-t)).symm⟩

theorem identified_charts (hn : 3 ≤ n+2) :
    ∃ p : ℝ → Space → ℝ → Chart K,
      ∀ᶠ z : ℝ × Space in atTop ×ˢ 𝓝 g, e.Identifies hn z.1 z.2 (p z.1 z.2) := by
  have ht : Tendsto center (𝓝 g) (𝓝 (center g)) :=
    (show Continuous center by unfold center;fun_prop).tendsto _
  have hq : Tendsto (fun z : ℝ × Space => (z.1,center z.2))
      (atTop ×ˢ 𝓝 g) (atTop ×ˢ 𝓝 (center g)) :=
    tendsto_fst.prodMk (ht.comp tendsto_snd)
  have hu : Tendsto (fun z : ℝ × Space => (z.2,0,e.r.physical hn z.1))
      (atTop ×ˢ 𝓝 g) (𝓝 e.origin) :=
    tendsto_snd.prodMk_nhds (tendsto_const_nhds.prodMk_nhds
      ((e.r.radius_limit hn).comp tendsto_fst))
  have hh : ∀ᶠ z : ℝ × Space in atTop ×ˢ 𝓝 g, ∃ p, e.Identifies hn z.1 z.2 p := by
    filter_upwards [hu.eventually e.live.eventually_nhds,hq.eventually (e.f.actual_field hn)]
      with z hz h
    obtain ⟨w,hw⟩ := h
    exact e.identifies_at hn z.1 z.2 hz hw
  obtain ⟨P,hP⟩ := eventual_selection hh
  exact ⟨fun R u => P (R,u),hP⟩

end Arena
end Rotating.Shape

namespace Rotating.PlanarLift.Device
open FPW FPW.ModeBanach FPW.CenterParameters FPW.StripPacked
open Filter Topology Metric Solid Set
variable (e : Device)
set_option maxHeartbeats 2800000

/-- The same integer e.N occurs in the planar device and in the physical family. -/
theorem labelled_from_match {n j K : ℕ} {hn : 3 ≤ n+1} (hr : e.Ready)
    (hd : (e.w.du (e.g,e.v) 1 e.w.L).re ≠ 0) (hcy : e.w.Cylinder (e.g,e.v))
    (r : Shell.Annuli) (hL : 0 < e.w.L) (hj : 1 ≤ j) (hs : j+1 = e.w.s)
    (q : Space × r.Turn → Inputs e.w.L)
    (p : ℝ → Space → ℝ → Circle.Chart hL hj K)
    (ha : AnalyticAt ℝ q (e.g,0,r.base))
    (hbase : ∀ᶠ a in 𝓝 e.g, ∀ u ∈ ball e.w.v₀ e.w.vRadius, e.linked a u →
      ∃ v : Circle.Chart hL hj K, v.U = e.w.U (a,u) ∧ q (a,0,r.base) = (v.C,v.low,v.Z))
    (turn : ∀ᶠ z : ℝ × Space in atTop ×ˢ 𝓝 e.g, ∀ᶠ t in 𝓝 (0:ℝ),
      let w := p z.1 z.2 t;
      q (rotate t z.2,t,r.physical hn z.1) = (w.C,w.low,w.Z) ∧
      ∀ θ, w.U e.w.L θ = (p z.1 z.2 0).U e.w.L (θ-t))
    (phys : ∀ᶠ z : ℝ × Space in atTop ×ˢ 𝓝 e.g, WithLabels e.N hn z.1 z.2 (p z.1 z.2 0)) :
    Labelled e.N 1 (axialDirection hn) := by
  obtain ⟨hw,_,_,_,_,_,_,_,hv,small,_,hlink,_,_,test⟩ := hr
  obtain ⟨v,hv',he⟩ := hbase.self_of_nhds e.v hv hlink
  let F := fun a => observe hL hj K d (q (a,0,r.base))
  have hf : AnalyticAt ℝ F e.g := by
    have h1 := (observe_analytic hL hj K d (Orbits.readout v.column) v.valid).comp_of_eq ha he
    exact h1.comp (f := fun a => (a,(0:ℝ),r.base)) (analyticAt_id.prod analyticAt_const)
  obtain ⟨hz,D,hD⟩ := test F hf.differentiableAt (by
    filter_upwards [hbase] with a h'
    intro u hu hu'
    obtain ⟨v',he',hq'⟩ := h' u hu hu'
    unfold F
    rw [hq']
    exact e.projected hs a u v' he')
  have h0 : v.column.projected d = 0 := by
    unfold F at hz
    rw [he] at hz
    exact hz
  exact labelled_of_charts r hn (by rw [hs];exact hw.regularity) d_ne e.g
    (by rw [hs];linarith) v h0 (by rwa [e.slope hcy v hv']) q ha he D hD p turn phys

end Rotating.PlanarLift.Device

namespace Rotating.Shape
open Set Filter Topology Metric FPW FPW.ModeBanach FPW.CenterParameters
open Spectral PlanarLift
set_option maxHeartbeats 3850000
set_option synthInstance.maxHeartbeats 76000
set_option synthInstance.maxSize 4096

theorem labelled_axis (D : Device) (hr : D.Ready)
    (hd : (D.w.du (D.g,D.v) 1 D.w.L).re ≠ 0) (hcy : D.w.Cylinder (D.g,D.v))
    {z : ℂ} (hz : D.PhysicalBase z) (hg : Good D.g)
    {K : ℕ} (hK : Radius K D.g) (n : ℕ) (hn : 3 ≤ n+2) :
    Labelled D.N 1 (axialDirection hn) := by
  have hgeo : RingGeometry D.M (2*A) D.N := hr.2.2.2.2.2.1
  let l : Layout := ⟨D.M,D.N,hgeo⟩
  obtain ⟨f⟩ := (l.site hg).build n
  let e : Arena D.g n K := ⟨l,hg,hK,z⁻¹,inv_ne_zero hz.1,f⟩
  obtain ⟨p,hp⟩ := e.identified_charts hn
  exact D.labelled_from_match (hn := hn) hr hd hcy e.r hL h5 rfl e.inputs p
    (e.input_limit hn).1 (Arena.planar_chart D e rfl rfl hz rfl)
    (hp.mono fun _ h => h.1) (hp.mono fun _ h => h.2)

end Rotating.Shape

namespace Rotating
open Shape Shape.Spectral PlanarLift Filter Topology

theorem fixed_count : ∃ m : ℕ, 0 < m ∧ ∀ n : ℕ, 3 ≤ n → ∀ k : ℝ, 0 < k →
    ∀ d : Point n, ‖d‖ = 1 → Labelled m k d := by
  obtain ⟨K,hK⟩ := cutoff
  obtain ⟨D,hr,⟨hg,hg'⟩,_,ht,hd,hcy⟩ := Device.choose_small (good_small.and hK) 0
  obtain ⟨z,hz⟩ := D.physical_base hr ht
  refine ⟨D.N,hr.2.2.2.1,?_⟩
  rintro (_|_|n) hn k hk d hu
  · omega
  · omega
  exact Labelled.pull hk hu (by simp [axialDirection]) (labelled_axis D hr hd hcy hz hg hg' n hn)

end Rotating

namespace ScatteringTest
open Set

theorem labelled_part {n : ℕ} {V : Set (Space n)}
    (h : Rotating.component V) : partOfObstacle V :=
  ⟨h.1,h.2.1,h.2.2.1,wall_component h.2.2.2.1,h.2.2.2.2⟩

theorem with_shared_components : commonComponents := by
  obtain ⟨m,hm,h⟩ := Rotating.fixed_count
  refine ⟨m,hm,?_⟩
  intro n hn k hk d
  obtain ⟨D,E,s,F,hD,hE,hnD,hnE,hs,hcl,labels,h1,h2⟩ := h n hn k hk d.val (by simp)
  have a := body hD hnD
  have b := body hE hnE
  obtain ⟨H,O,P,rfl,rfl,hH,hO,hsub,hP,hsep,hdis⟩ := labels
  have strict : closure H ⊂ O := by
    refine ⟨hsub,fun he => hcl.2 ?_⟩
    rw [closure_union,closure_union]
    exact union_subset_union (closure_minimal he isClosed_closure) Subset.rfl
  have nh : (⋃ i, P i).Nonempty :=
    (hP ⟨0,hm⟩).2.1.nonempty.mono (subset_iUnion _ _)
  exact ⟨H,O,P,s,fun e => F e.val,labelled_part hH,labelled_part hO,strict,
    fun i => labelled_part (hP i),
    fun i => ⟨(hsep i).mono_left (hsub.trans subset_closure),hsep i⟩,hdis,nh,
    a,b,hs,hcl,physical d a h1,physical d b h2⟩

end ScatteringTest
#print axioms Rotating.fixed_count
#print axioms ScatteringTest.with_shared_components
