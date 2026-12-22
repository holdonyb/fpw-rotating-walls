import ArenaChart
noncomputable section
namespace Rotating.Shape
open Set Filter Topology Metric FPW FPW.ModeBanach FPW.CenterParameters
open Energy Energy.Meridian Energy.PlaneTransfer Energy.ProfileCut
open scoped Real
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 76000
set_option synthInstance.maxSize 4096

open Spectral EndTrace
namespace Arena
variable {g : Space} {n K : ℕ} (e : Arena g n K)

open PlanarLift
theorem planar_chart (D : Device) (e : Arena D.g n K)
    (hm : e.l.M = D.M) (hn : e.l.N = D.N) {z : ℂ} (hz : D.PhysicalBase z) (hc : e.c = z⁻¹) :
    ∀ᶠ u in 𝓝 D.g, ∀ v ∈ ball D.w.v₀ D.w.vRadius, D.linked u v →
      ∃ p : Chart K, p.U = D.w.U (u,v) ∧ e.inputs (u,0,e.r.base) = (p.C,p.low,p.Z) := by
  have ht : Tendsto center (𝓝 D.g) (𝓝 (center D.g)) :=
    (show Continuous center by unfold center;fun_prop).tendsto _
  have hx : Tendsto (fun u => (u,0,e.r.base)) (𝓝 D.g) (𝓝 e.origin) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [hz.2,ht.eventually e.f.limit_field,hx.eventually e.live] with u hu hf hl
  intro v hv hv'
  obtain ⟨⟨φ,hφ⟩,_,_,hp⟩ := hu
  obtain ⟨s₀,far,hsol,_,_,he⟩ := hp φ hφ v hv hv'
  obtain ⟨w,hw⟩ := hf
  have hsol' : Solution 1 1 (shapeDomain φ a ∪ microArray e.l.M e.l.N) s₀ far := by
    rw [hm,hn];exact hsol
  have hh := e.l.flat_values e.small (u := u) hl.valid_shape hw hφ hsol'
  have hs := State.smooth_total hw.state (e.site.op _) hw.smooth
  apply hl.chart (w := w) hw.state hs (D.w.U (u,v))
  intro x h θ
  change D.w.U (u,v) x θ = e.c * w ((mainSurface u 0).P x θ)
  rw [hh x h θ,hc,he x h θ,inv_mul_cancel_left₀ hz.1]

end Arena
end Rotating.Shape
#print axioms Rotating.Shape.Arena.planar_chart
