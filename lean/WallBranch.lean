import IncidentCritical
import Regression

noncomputable section
namespace Rotating.Orbits
open FPW FPW.ModeBanach Filter Topology Metric OrbitCheck
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- Keep angle and exterior parameters independent. Local uniqueness for
the entire graph identifies an exact zero orbit even though translations
on the whole shape space are not differentiable in operator norm. -/
theorem branch (F : Space × (ℝ × Y) → Space) (x : Space) (w : Y)
    (ha : AnalyticAt ℝ F (x,0,w)) (hz : F (x,0,w) = 0)
    (A : Space ≃L[ℝ] Space)
    (hd : HasFDerivAt (fun y => F (y,0,w)) A.toContinuousLinearMap x) :
    ∃ G : Y → Space, Tendsto G (𝓝 w) (𝓝 x) ∧
      ∀ᶠ p in 𝓝 w, F (G p,0,p) = 0 ∧
        ((∀ᶠ t in 𝓝 (0:ℝ), F (rotate t (G p),t,p) = 0) →
          AnalyticAt ℝ (fun t => rotate t (G p)) 0) := by
  let H := fun z : Space × (ℝ × Y) => F (z.1+x,z.2)
  have hH : AnalyticAt ℝ H (0,0,w) := by
    have hf := (ContinuousLinearMap.fst ℝ Space (ℝ × Y)).analyticAt (0,0,w)
    have hs := (ContinuousLinearMap.snd ℝ Space (ℝ × Y)).analyticAt (0,0,w)
    exact ha.comp_of_eq ((hf.add (analyticAt_const (v := x))).prod hs)
      (Prod.ext (zero_add x) rfl)
  have h0 : H (0,0,w) = 0 := by simpa only [H,zero_add] using hz
  have hD : HasFDerivAt (fun y => H (y,0,w)) A.toContinuousLinearMap 0 := by
    have h1 : HasFDerivAt (fun y => F (y,0,w)) A.toContinuousLinearMap ((0:Space)+x) := by
      rwa [zero_add]
    have h2 := (hasFDerivAt_id (𝕜 := ℝ) (0:Space)).add_const x
    exact h1.comp 0 h2
  obtain ⟨g,r,δ,K,hg⟩ := implicitWall_exists hH h0 hD
  let G := fun p : Y => g (0,p) + x
  have hG : Tendsto G (𝓝 w) (𝓝 x) := by
    have h1 := (hg.analytic _ (mem_ball_self hg.input_pos)).continuousAt.tendsto
    rw [hg.at_base] at h1
    simpa only [zero_add,Function.comp_apply,id_eq,G] using!
      ((h1.comp (tendsto_const_nhds.prodMk_nhds tendsto_id)).add_const x)
  refine ⟨G,hG,?_⟩
  have ht : Tendsto (fun p : Y => ((0:ℝ),p)) (𝓝 w) (𝓝 (0,w)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [ht.eventually (ball_mem_nhds _ hg.input_pos)] with p hp
  refine ⟨hg.projected_zero _ hp,fun h => ?_⟩
  have hs : ‖G p - x‖ < r := by
    rw [show G p - x = g (0,p) by unfold G;abel]
    exact (hg.small (0,p) hp).trans (half_lt_self hg.shape_pos)
  have hm : AnalyticAt ℝ (fun t : ℝ => (t,p)) 0 := analyticAt_id.prod analyticAt_const
  have hb := ((hg.analytic (0,p) hp).comp (f := fun t : ℝ => (t,p)) hm).add
    (analyticAt_const (v := x))
  apply hb.congr
  have hh := (orbit_cont (G p)).tendsto
  rw [start] at hh
  filter_upwards [h,hm.continuousAt.eventually (isOpen_ball.mem_nhds hp),
    (hh.sub_const x).norm.eventually (gt_mem_nhds hs)] with t h1 h2 h3
  have he : g (t,p) = rotate t (G p) - x :=
    hg.unique _ h2 _ h3 (by simpa only [H,sub_add_cancel] using h1)
  change g (t,p) + x = rotate t (G p)
  rw [he,sub_add_cancel]

end Rotating.Orbits
#print axioms Rotating.Orbits.branch
