import ArenaChart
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

theorem eventual_selection {X Y : Type} {l : Filter X} [NeBot l]
    {P : X → Y → Prop} (h : ∀ᶠ x in l, ∃ y, P x y) :
    ∃ f : X → Y, ∀ᶠ x in l, P x (f x) := by
  classical
  obtain ⟨x,y,_⟩ := h.exists
  refine ⟨fun z => if hz : ∃ v, P z v then hz.choose else y,?_⟩
  filter_upwards [h] with z hz
  rw [dif_pos hz]
  exact hz.choose_spec

def spun (u : Space) (k : e.r.Params) (t : ℝ) : e.X := (rotate t u,t,k)
theorem spun_zero (u : Space) (k : e.r.Params) : e.spun u k 0 = (u,0,k) := by
  rw [spun,OrbitCheck.start]

theorem spun_near (u : Space) (k : e.r.Params) :
    Tendsto (e.spun u k) (𝓝 0) (𝓝 (u,0,k)) := by
  have ht : Tendsto (fun t => rotate t u) (𝓝 0) (𝓝 u) := by
    simpa only [OrbitCheck.start] using (OrbitCheck.orbit_cont u).tendsto
  exact ht.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)

variable {e} {u : Space} {k : e.r.Params} {t : ℝ} {w : Wave 2}

theorem rotate_chart (h : e.Live (u,0,k)) (ht : e.Live (e.spun u k t))
    (hw : e.localField (u,0,k) w) (hs : InteriorSmooth (e.site.V (center u)) w) :
    ∃ p : Chart K, e.inputs (e.spun u k t) = (p.C,p.low,p.Z) ∧
      ∀ θ, p.U L θ = e.c * w ((mainSurface u 0).P L (θ-t)) := by
  have hq : Valid ((rotate t u,t),0) := ht.valid_shape
  have eq : home (center u) '' e.site.K = home ((rotate t u,t),0) '' e.site.K :=
    e.l.holes_spin (u := u) (t := t) h.valid_shape hq
  have he : e.site.V ((rotate t u,t),0) = e.site.V (center u) := by
    rw [Site.V,Site.V,eq]
  have hw' : e.localField (e.spun u k t) w :=
    e.f.state_copy (q := center u) (q' := ((rotate t u,t),0)) (k := k) h.at_zero ht.at_zero eq hw
  have hs' : InteriorSmooth (e.site.V (e.pl (e.spun u k t),0)) w := by
    change InteriorSmooth (e.site.V ((rotate t u,t),0)) w
    rw [he];exact hs
  obtain ⟨p,hp,hi⟩ := ht.chart hw' hs' (fun x θ => e.c * w ((mainSurface (rotate t u) t).P x θ))
    (fun _ _ _ => rfl)
  refine ⟨p,hi,fun θ => ?_⟩
  rw [hp]
  exact congrArg (fun y => e.c * w y) (home_shift hq
    (show L ∈ Icc 0 T from ⟨hL.le,by unfold T;linarith [hL]⟩) θ)

end Arena
end Rotating.Shape
#print axioms Rotating.Shape.Arena.rotate_chart
#print axioms Rotating.Shape.Arena.spun_near
