import ArenaSpin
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
def Works (hn : 3 ≤ n+2) (R : ℝ) (u : Space) (p : ℝ → Chart K) : Prop :=
  (∀ᶠ t in 𝓝 (0:ℝ), e.inputs (rotate t u,t,e.r.physical hn R) = ((p t).C,(p t).low,(p t).Z) ∧
    ∀ θ, (p t).U L θ = (p 0).U L (θ-t)) ∧
  Realizes hn R u (p 0)

theorem charts_at (hn : 3 ≤ n+2) (R : ℝ) (u : Space)
    (hl : ∀ᶠ z in 𝓝 ((u,0,e.r.physical hn R) : e.X), e.Live z)
    {w : Wave 2} (hw : e.site.Physical n R (center u)
      (e.f.field (center u,e.r.physical hn R)) (e.f.u (center u,e.r.physical hn R)).2 w) :
    ∃ p, e.Works hn R u p := by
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
  refine ⟨p,?_,e.l.realizes e.small (u := u) h.valid_shape hn hw e.nz (p 0) h0⟩
  filter_upwards [hp] with t h'
  exact ⟨h'.1,fun θ => (h'.2 θ).trans (h0 (θ-t)).symm⟩

theorem physical_charts (hn : 3 ≤ n+2) :
    ∃ p : ℝ → Space → ℝ → Chart K,
      ∀ᶠ z : ℝ × Space in atTop ×ˢ 𝓝 g, e.Works hn z.1 z.2 (p z.1 z.2) := by
  have ht : Tendsto center (𝓝 g) (𝓝 (center g)) :=
    (show Continuous center by unfold center;fun_prop).tendsto _
  have hq : Tendsto (fun z : ℝ × Space => (z.1,center z.2))
      (atTop ×ˢ 𝓝 g) (atTop ×ˢ 𝓝 (center g)) :=
    tendsto_fst.prodMk (ht.comp tendsto_snd)
  have hu : Tendsto (fun z : ℝ × Space => (z.2,0,e.r.physical hn z.1))
      (atTop ×ˢ 𝓝 g) (𝓝 e.origin) :=
    tendsto_snd.prodMk_nhds (tendsto_const_nhds.prodMk_nhds
      ((e.r.radius_limit hn).comp tendsto_fst))
  have hh : ∀ᶠ z : ℝ × Space in atTop ×ˢ 𝓝 g, ∃ p, e.Works hn z.1 z.2 p := by
    filter_upwards [hu.eventually e.live.eventually_nhds,hq.eventually (e.f.actual_field hn)]
      with z hz h
    obtain ⟨w,hw⟩ := h
    exact e.charts_at hn z.1 z.2 hz hw
  obtain ⟨P,hP⟩ := eventual_selection hh
  exact ⟨fun R u => P (R,u),hP⟩

end Arena
end Rotating.Shape
#print axioms Rotating.Shape.Arena.physical_charts
