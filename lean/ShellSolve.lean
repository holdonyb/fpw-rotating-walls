import ShellGeometry
import ShellPair

noncomputable section
namespace Rotating.Shell
open Filter Topology Set Metric MeasureTheory
open scoped NNReal

namespace Annuli
variable (r : Annuli)
abbrev Params := ℝ × C(r.Inner × r.Outer,ℂ)
def base : r.Params := (0,flat r.bands)
def physical {n : ℕ} (hn : 3 ≤ n) (R : ℝ) : r.Params := (R⁻¹,curved r.bands hn R)

theorem radius_bound {n : ℕ} (hn : 3 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℝ in atTop,
      dist (r.physical hn R) r.base ≤ C / Real.sqrt R := by
  obtain ⟨C,hC,h⟩ := kernel_rate r.bands hn
  refine ⟨max 1 C,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with R hR h1
  have hr : 0 < R := by linarith
  rw [physical,base,Prod.dist_eq,dist_zero_right,dist_eq_norm]
  apply max_le
  · rw [Real.norm_eq_abs,abs_of_pos (by positivity),← one_div]
    have hs : Real.sqrt R ≤ R := Real.sqrt_le_iff.mpr ⟨hr.le,by nlinarith⟩
    exact (div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos_of_pos hr) hs).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  · exact hR.trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))

theorem radius_limit {n : ℕ} (hn : 3 ≤ n) :
    Tendsto (r.physical hn) atTop (𝓝 r.base) := by
  obtain ⟨C,_,h⟩ := r.radius_bound hn
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) h
    (tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop)

variable {X E Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def project : (X × r.Params) →L[ℝ] (X × ℝ) :=
  (ContinuousLinearMap.fst ℝ X r.Params).prod
    ((ContinuousLinearMap.fst ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ X r.Params))

def selectKernel : (X × r.Params) →L[ℝ] C(r.Inner × r.Outer,ℂ) :=
  (ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ X r.Params)

theorem solve {μ : Measure r.Outer}
    (A : X × ℝ → E →L[ℝ] Z) (b : X × ℝ → Z)
    (J : C(r.Inner,ℂ) →L[ℝ] Z) (B : E →L[ℝ] Lp ℂ 1 μ)
    (x : X) (a : E ≃L[ℝ] Z) (he : A (x,0) = a.toContinuousLinearMap)
    (ha : AnalyticAt ℝ A (x,0)) (hb : AnalyticAt ℝ b (x,0))
    (cancel : ∀ f, returnMap B (flat r.bands) (a.symm (J f)) = 0)
    (init : returnMap B (flat r.bands) (a.symm (b (x,0))) = 0) :
    ∃ u : X × r.Params → E × C(r.Inner,ℂ),
      AnalyticAt ℝ u (x,r.base) ∧ u (x,r.base) = (a.symm (b (x,0)),0) ∧
      ∀ᶠ p in 𝓝 (x,r.base),
        A (p.1,p.2.1) (u p).1 - J (u p).2 = b (p.1,p.2.1) ∧
        (∀ z : r.Inner, (u p).2 z = ∫ t, p.2.2 (z,t) * B (u p).1 t ∂μ) ∧
        Function.Bijective (coupled J (A (p.1,p.2.1)) (returnMap B p.2.2)) := by
  let P := r.project (X := X)
  let Q := r.selectKernel (X := X)
  have h1 : AnalyticAt ℝ (A ∘ P) (x,r.base) :=
    AnalyticAt.comp (f := P) ha (P.analyticAt _)
  have h2 : AnalyticAt ℝ (b ∘ P) (x,r.base) :=
    AnalyticAt.comp (f := P) hb (P.analyticAt _)
  let K : C(r.Inner × r.Outer,ℂ) →L[ℝ] E →L[ℝ] C(r.Inner,ℂ) := returnMap B
  have h3 : AnalyticAt ℝ (K ∘ Q) (x,r.base) :=
    AnalyticAt.comp (f := Q) (g := K)
      (ContinuousLinearMap.analyticAt (F := E →L[ℝ] C(r.Inner,ℂ)) K _) (Q.analyticAt _)
  obtain ⟨u,hu,hu0,h⟩ := coupled_family (A := A ∘ P) (K := K ∘ Q) (b := b ∘ P) (x := (x,r.base)) J a he h1 h3 h2 cancel init
  refine ⟨u,hu,hu0,?_⟩
  filter_upwards [h] with p hp
  refine ⟨hp.1,fun z => ?_,hp.2.2⟩
  have hh : returnMap B p.2.2 (u p).1 z + (u p).2 z = 0 :=
    DFunLike.congr_fun hp.2.1 z
  rw [return_integral,neg_add_eq_zero] at hh
  exact hh.symm

theorem derivative_rate {n : ℕ} (hn : 3 ≤ n)
    {x : X} {u : X × r.Params → E} (hu : AnalyticAt ℝ u (x,r.base)) (j : ℕ) :
    ∃ δ C : ℝ, 0 < δ ∧ ∀ᶠ R : ℝ in atTop, ∀ a ∈ ball x δ,
      dist (iteratedFDeriv ℝ j u (a,r.physical hn R))
        (iteratedFDeriv ℝ j u (a,r.base)) ≤ C / Real.sqrt R := by
  obtain ⟨δ,M,hδ,h⟩ := mixed_control hu j
  obtain ⟨C,hC,hb⟩ := r.radius_bound hn
  refine ⟨δ,M*C,hδ,?_⟩
  filter_upwards [hb,(r.radius_limit hn).eventually (ball_mem_nhds _ hδ)] with R hR hr
  intro a ha
  rw [mul_div_assoc]
  exact (h a ha _ hr).trans (mul_le_mul_of_nonneg_left hR M.coe_nonneg)

end Annuli
end Rotating.Shell
#print axioms Rotating.Shell.Annuli.solve
#print axioms Rotating.Shell.Annuli.derivative_rate