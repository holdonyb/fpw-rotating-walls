import ArenaInputs
noncomputable section
namespace Rotating.Shape
open Set Filter Topology Metric FPW FPW.ModeBanach FPW.CenterParameters
open Energy Energy.Meridian Energy.PlaneTransfer Energy.ProfileCut
open scoped Real
set_option maxHeartbeats 1950000
set_option synthInstance.maxHeartbeats 76000
set_option synthInstance.maxSize 4096

open Spectral EndTrace
namespace Arena
variable {g : Space} {n K : ℕ} (e : Arena g n K)

structure Live (z : e.X) : Prop where
  an : AnalyticAt ℝ e.energy (z,0)
  valid : Ready K (exponent n) (e.ctl z)
  moves : ∀ᶠ h in 𝓝 (0:Plane), e.f.Live (e.atVal z h)

theorem live : ∀ᶠ z in 𝓝 e.origin, e.Live z := by
  have ht : Tendsto (fun z : e.X => (z,(0:Plane))) (𝓝 e.origin) (𝓝 (e.origin,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have he : ∀ᶠ y in 𝓝 (e.origin,0), e.f.Live (e.atVal y.1 y.2) :=
    (e.r.turnShift.continuous.tendsto _).eventually e.f.live
  have hv : ∀ᶠ z in 𝓝 e.origin, Ready K (exponent n) (e.ctl z) :=
    (e.ctlL.continuous.tendsto e.origin).eventually (e.reach.near _)
  filter_upwards [ht.eventually e.energy_an.eventually_analyticAt,hv,ht.eventually he.eventually_nhds]
    with z ha hz hm
  exact ⟨ha,hz,(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hm⟩

def localField (z : e.X) (w : Wave 2) : Prop :=
  e.site.localState n ((e.pl z,0),z.2.2.1) (e.energy (z,0)) w

variable {e} {z : e.X} {w : Wave 2}

theorem Live.at_zero (h : e.Live z) : e.f.Live (e.atVal z 0) := h.moves.self_of_nhds

theorem Live.valid_shape (h : e.Live z) : Valid (e.pl z,0) := h.at_zero.1.valid

theorem Live.sliding (h : e.Live z) (hw : e.localField z w) :
    ∀ᶠ v in 𝓝 (0:Plane), e.site.V (e.pl z,v) = e.site.V (e.pl z,0) ∧
      e.site.localState n ((e.pl z,v),z.2.2.1) (e.energy (z,v)) w := by
  filter_upwards [h.moves] with v hv
  have he : home (e.pl z,0) '' e.site.K = home (e.pl z,v) '' e.site.K :=
    e.l.holes_slide (u := z.1) (t := z.2.1) h.valid_shape hv.1.valid
  exact ⟨by rw [Site.V,Site.V,he],
    e.f.state_copy (q := (e.pl z,0)) (q' := (e.pl z,v)) (k := z.2.2)
      h.at_zero hv he hw⟩

end Arena
end Rotating.Shape
#print axioms Rotating.Shape.Arena.live
#print axioms Rotating.Shape.Arena.Live.sliding
