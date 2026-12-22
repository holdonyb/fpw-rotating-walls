import Rotating.Planar
import FPW.ImplicitWall

noncomputable section
namespace Rotating
open Filter Topology
variable {X V Z Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- A small return operator K after the fixed central response C(x).
Both the free field and K may vary. -/
def incident (C : X → V →L[ℝ] Z) (p : V × (Z →L[ℝ] V)) (x : X) :=
  Ring.inverse (1 - p.2.comp (C x)) p.1

theorem small_return (C : X → V →L[ℝ] Z) (hc : AnalyticAt ℝ C 0)
    {F : X × V → Y} {v₀ : V} {A : X ≃L[ℝ] Y}
    (ha : AnalyticAt ℝ F (0,v₀)) (hz : F (0,v₀) = 0)
    (href : HasFDerivAt (fun x => F (x,v₀)) A.toContinuousLinearMap 0) :
    ∀ᶠ p : V × (Z →L[ℝ] V) in 𝓝 (v₀,0), ∃ x : X,
      incident C p x = p.1 + p.2 (C x (incident C p x)) ∧
      F (x,incident C p x) = 0 ∧ ∃ B : X ≃L[ℝ] Y,
        HasFDerivAt (fun g => F (g,incident C p g)) B.toContinuousLinearMap x := by
  let P := V × (Z →L[ℝ] V)
  let p₀ : V × (Z →L[ℝ] V) := (v₀,0)
  let z₀ : X × P := (0,p₀)
  let T : X × P → V →L[ℝ] V := fun z => 1 - z.2.2.comp (C z.1)
  let U : X × P → V := fun z => incident C z.2 z.1
  let S : X × P → Y := fun z => F (z.1,U z)
  have h1 : T z₀ = 1 := by simp [T,z₀,p₀]
  have hu (x : X) : U (x,p₀) = v₀ := by simp [U,incident,p₀]
  have hs (x : X) : S (x,p₀) = F (x,v₀) := by simp only [S,hu]
  have hfst := (ContinuousLinearMap.fst ℝ X P).analyticAt z₀
  have hsnd := (ContinuousLinearMap.snd ℝ X P).analyticAt z₀
  have hb := ((ContinuousLinearMap.fst ℝ V (Z →L[ℝ] V)).analyticAt (z₀.2)).comp (f := fun z : X × P => z.2) hsnd
  have hK := ((ContinuousLinearMap.snd ℝ V (Z →L[ℝ] V)).analyticAt (z₀.2)).comp (f := fun z : X × P => z.2) hsnd
  have hT : AnalyticAt ℝ T z₀ := analyticAt_const.sub
    (((ContinuousLinearMap.compL ℝ V Z V).analyticAt_bilinear _).comp₂ hK (hc.comp (f := fun z : X × P => z.1) hfst))
  have hi : AnalyticAt ℝ Ring.inverse (T z₀) := by
    rw [h1]
    exact analyticAt_inverse (𝕜 := ℝ) (1 : (V →L[ℝ] V)ˣ)
  have hU : AnalyticAt ℝ U z₀ :=
    ((ContinuousLinearMap.apply ℝ V).analyticAt_bilinear _).comp₂ hb (hi.comp (f := T) hT)
  have hF : AnalyticAt ℝ S z₀ := by
    have he : AnalyticAt ℝ F (z₀.1,U z₀) := by simpa only [z₀,hu] using ha
    exact he.comp (f := fun z : X × P => (z.1,U z)) (hfst.prod hU)
  have hder : HasFDerivAt (fun x => S (x,p₀)) A.toContinuousLinearMap 0 := by
    simpa only [hs] using href
  obtain ⟨G,r,δ,K,hG⟩ := FPW.implicitWall_exists hF ((hs 0).trans hz) hder
  have hn := Metric.ball_mem_nhds p₀ hG.input_pos
  have hg : Tendsto G (𝓝 p₀) (𝓝 0) := by
    simpa only [hG.at_base] using
      (hG.analytic p₀ (Metric.mem_ball_self hG.input_pos)).continuousAt.tendsto
  have hsol : ∀ᶠ p in 𝓝 p₀, S (G p,p) = 0 ∧
      HasFDerivAt (fun _ : X => p) (0 : X →L[ℝ] P) (G p) := by
    filter_upwards [hn] with p hp
    exact ⟨hG.projected_zero p hp,hasFDerivAt_const _ _⟩
  have hfull := finite_feedback (v := fun p _ => p) (D := fun _ => 0)
    hF hder hg tendsto_id tendsto_const_nhds hsol
  have ht : Tendsto (fun p => T (G p,p)) (𝓝 p₀) (𝓝 1) := by
    rw [← h1]
    exact hT.continuousAt.tendsto.comp (hg.prodMk_nhds tendsto_id)
  filter_upwards [hfull,ht.eventually (Units.isOpen.eventually_mem isUnit_one)] with p hp hi'
  refine ⟨G p,?_,hp⟩
  have he : T (G p,p) * Ring.inverse (T (G p,p)) = 1 := Ring.mul_inverse_cancel _ hi'
  have h : incident C p (G p) - p.2 (C (G p) (incident C p (G p))) = p.1 :=
    DFunLike.congr_fun he p.1
  exact sub_eq_iff_eq_add.mp h

end Rotating
