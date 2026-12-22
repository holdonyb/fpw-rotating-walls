import FPW.WallFlux
import Rotating.Continuation

/-! Exact critical width and zero trace for an arbitrary real coefficient,
including a non-radial potential. Order s+1 here is s in the paper. -/
noncomputable section
namespace Rotating
open FPW FPW.StripPacked FPW.WallProjection FPW.ModeBanach Set Metric
open scoped ComplexConjugate

variable {L : ℝ} {s : ℕ}

structure Column (hL : 0 < L) (hs : 1 ≤ s) (K : ℕ) where
  coeff : StripPacked (2*L)
  low : StripPacked (2*L)
  outer : StripEndpoint
  u : ℤ → ℝ → ℂ
  du : ℤ → ℝ → ℂ
  valid : Admissible (by linarith : 0 < 2*L) hs K coeff
  realCoeff : ∀ n x, x ∈ Icc 0 (2*L) → raw s coeff (-n) x = conj (raw s coeff n x)
  finite : ∃ M : ℝ, ∀ n, ∀ x ∈ Icc 0 (2*L), ‖u n x‖ ≤ M
  cont : ∀ n, ContinuousOn (u n) (Icc 0 (2*L))
  measured : ∀ n, EqOn (raw (s+1) low n) (stripLower K u n) (Icc 0 (2*L))
  terminal : endpoint (s+1) outer = fun j => u j (2*L)
  innerZero : ∀ n, u n 0 = 0
  first : ∀ n x, x ∈ Ioo 0 (2*L) → HasDerivAt (u n) (du n x) x
  second : ∀ n x, x ∈ Ioo 0 (2*L) → HasDerivAt (du n)
    (stripFreq n ^ 2 • u n x - stripAngularProduct (raw s coeff) u n x) x

namespace Column
variable {hL : 0 < L} {hs : 1 ≤ s} {K : ℕ}
def packed (v : Column hL hs K) : StripPacked (2*L) :=
  solution (by linarith) hs K v.coeff v.low v.outer

def projected (v : Column hL hs K) (d : ℝ) : Space :=
  traceMap hL (s+1) d v.packed

theorem band (v : Column hL hs K) :
    stripB (2*L) (s+1) v.u ∧
      ∀ n, EqOn (raw (s+1) v.packed n) (v.u n) (Icc 0 (2*L)) := by
  have hT : 0 < 2*L := by linarith
  obtain ⟨M, hM⟩ := v.finite
  have hz := endpoint_summable (s+1) v.outer
  rw [v.terminal] at hz
  have hu := bounded_to_uniformSq hT hs K (s+1) (raw_mem hT s v.coeff) v.cont hM hz
    v.innerZero (fun n _ => v.first n) (fun n _ => v.second n)
  exact solution_recover hT hs K v.coeff v.low v.outer v.valid hu v.measured
    v.terminal v.innerZero (fun n _ => v.first n) (fun n _ => v.second n)

theorem exact_zero (v : Column hL hs K) {d : ℝ} (hd : d ≠ 0)
    (hz : v.projected d = 0) (transverse : (v.du 1 L).re ≠ 0) :
    (∀ j, v.u j L = 0) ∧ (∀ θ, middleValue L (s+1) v.packed θ = 0) := by
  obtain ⟨hu,he⟩ := v.band
  have hflux := WallFlux.flux_zero hL (by linarith : L < 2*L) hs
    (raw_mem (by linarith : 0 < 2*L) s v.coeff) v.realCoeff hu v.innerZero v.first v.second
  have hz' := WallFlux.projected_zero hL (s+1) hd v.packed
    (fun n => he n ⟨hL.le, by linarith⟩) hz transverse hflux
  exact ⟨hz'.1,hz'.2.2⟩

theorem analytic_projected {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {v : X → Column hL hs K} {x : X} (d : ℝ)
    (hc : AnalyticAt ℝ (fun y => (v y).coeff) x)
    (hl : AnalyticAt ℝ (fun y => (v y).low) x)
    (ho : AnalyticAt ℝ (fun y => (v y).outer) x) :
    AnalyticAt ℝ (fun y => (v y).projected d) x :=
  ((traceMap hL (s+1) d).analyticAt _).comp
    (solution_analyticAt (by linarith : 0 < 2*L) hs K hc hl ho (v x).valid)

end Column
end Rotating
