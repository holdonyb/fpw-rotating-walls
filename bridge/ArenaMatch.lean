import ArenaPhysical
import ArenaFlat
noncomputable section
namespace Rotating.Shape
open Set Filter Topology Metric FPW FPW.ModeBanach FPW.CenterParameters
open Energy Energy.Meridian Energy.PlaneTransfer Energy.ProfileCut
open scoped Real
set_option maxHeartbeats 3850000
set_option synthInstance.maxHeartbeats 76000
set_option synthInstance.maxSize 4096

open Spectral PlanarLift

theorem matched_in_arena (D : Device) {n K : ℕ} (e : Arena D.g n K)
    (hm : e.l.M = D.M) (hn : e.l.N = D.N) {z : ℂ} (hz : D.PhysicalBase z)
    (hc : e.c = z⁻¹) (hd : 3 ≤ n+2) : D.Matched hd := by
  obtain ⟨p,hp⟩ := e.physical_charts hd
  refine ⟨e.r,5,K,hL,h5,e.inputs,p,rfl,(e.input_limit hd).1,
    Arena.planar_chart D e hm hn hz hc,?_,?_⟩
  · exact hp.mono fun _ h => h.1
  exact hp.mono fun _ h => h.2

theorem matched (D : Device) (hr : D.Ready)
    {z : ℂ} (hz : D.PhysicalBase z) (hg : Good D.g)
    {K : ℕ} (hK : Radius K D.g) (n : ℕ) (hn : 3 ≤ n+1) : D.Matched hn := by
  cases n with
  | zero => omega
  | succ n =>
    have hgeo : RingGeometry D.M (2*A) D.N := hr.2.2.2.2.2.1
    let l : Layout := ⟨D.M,D.N,hgeo⟩
    obtain ⟨f⟩ := (l.site hg).build n
    let e : Arena D.g n K := ⟨l,hg,hK,z⁻¹,inv_ne_zero hz.1,f⟩
    exact matched_in_arena D e rfl rfl hz rfl hn

end Rotating.Shape
#print axioms Rotating.Shape.matched
