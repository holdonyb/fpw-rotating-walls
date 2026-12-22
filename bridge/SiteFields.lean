import SiteSolve

noncomputable section
namespace Rotating.Shape
open MeasureTheory Set Filter Topology Metric FPW FPW.ModeBanach FPW.CenterParameters
open Energy Energy.Coordinates Energy.Dilation Energy.Meridian Shell Weak
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 60000
set_option synthInstance.maxSize 4096

namespace Site
variable {g : Space} (a : Site g)

namespace Family
variable {a} {n : ℕ} (f : a.Family n)

def field (p : a.Data) := (f.u p).1

theorem field_analytic : AnalyticAt ℝ f.field a.ref :=
  ((ContinuousLinearMap.fst ℝ (H a.Ω) a.Inner).analyticAt _).comp f.analytic

theorem limit_field :
    ∀ᶠ q in 𝓝 (center g), ∃ w, a.Flat n q (f.field (q,a.b.rings.r.base)) w := by
  have hc : Tendsto (fun q => (q,(0:ℝ))) (𝓝 (center g)) (𝓝 (Setup.reference g)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [f.flat,a.match_gap f.consistent,hc.eventually (a.fit f.consistent)]
    with q he hg h
  exact a.flat h _ (hg _ he) he

theorem actual_field (hn : 3 ≤ n+2) :
    ∀ᶠ z : ℝ × Params in atTop ×ˢ 𝓝 (center g),
      let p := (z.2,a.b.rings.r.physical hn z.1)
      ∃ w, a.Physical n z.1 z.2 (f.field p) (f.u p).2 w := by
  have ht : Tendsto (fun z : ℝ × Params => (z.2,a.b.rings.r.physical hn z.1))
      (atTop ×ˢ 𝓝 (center g)) (𝓝 a.ref) :=
    tendsto_snd.prodMk_nhds ((a.b.rings.r.radius_limit hn).comp tendsto_fst)
  have hs : Tendsto (fun z : ℝ × Params => (z.2,z.1⁻¹))
      (atTop ×ˢ 𝓝 (center g)) (𝓝 (Setup.reference g)) :=
    tendsto_snd.prodMk_nhds (tendsto_inv_atTop_zero.comp tendsto_fst)
  have hr : ∀ᶠ z : ℝ × Params in atTop ×ˢ 𝓝 (center g), a.b.radius < z.1 :=
    tendsto_fst.eventually (eventually_gt_atTop _)
  filter_upwards [ht.eventually f.law,hs.eventually (a.fit f.consistent),hr]
    with z he h hz
  exact a.physical hn hz h _ _ he.2.1 he.1

end Family
end Site
end Rotating.Shape
#print axioms Rotating.Shape.Site.Family.actual_field
#print axioms Rotating.Shape.Site.Family.limit_field
