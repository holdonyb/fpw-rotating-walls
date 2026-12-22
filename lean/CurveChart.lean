import CurveRead

noncomputable section
namespace Rotating.TraceReader
open Filter Topology MeasureTheory Set FPW FPW.StripPacked FPW.ModeBanach Circle EndTrace
open scoped Real
variable {H Y : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]


set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

theorem from_values {s K : ℕ} {L : ℝ} {hL : 0 < L} {hs : 1 ≤ s}
    (w : Chart hL hs K) (T : H →L[ℝ] StripEndpoint)
    (P : H →L[ℝ] StripPacked (2*L))
    {x : Space × Y} {u : (Space × Y) × Point 2 → H}
    (hu : AnalyticAt ℝ u (x,0)) (frame : Space × Y → Frame)
    (C : Space × Y → StripPacked (2*L)) (hc₀ : C x = w.C)
    (p d : ℝ → Point 2) (hd : ∀ t, HasDerivAt p (d t) t)
    (v : Fin 2 → ℝ → ℂ) (hv : ∀ i t, v i t = (d t i : ℂ))
    (hc : ∀ i, Continuous (v i)) (hp : ∀ i, Function.Periodic (v i) (2*π))
    (ht : ∀ q, q < s+1 → ∀ i k, tangent q (frame x q i) k = mean k (v i))
    (W : Index → Wave 2)
    (hw : ∀ ν : Index, ν.length ≤ s+1 → ∀ᶠ h in 𝓝 (0 : Point 2),
      ∀ t, ContinuousAt (W ν) (p t + h))
    (hW : ∀ ν : Index, ν.length < s+1 → ∀ᶠ h in 𝓝 (0 : Point 2),
      ∀ t, DifferentiableAt ℝ (W ν) (p t + h) ∧
        ∀ i, partialD i (W ν) (p t + h) = W (i::ν) (p t + h))
    (hper : p (2*π) = p 0)
    (touch : ∀ t, W [] (p t) = w.U (2*L) t)
    (hbase : ∀ j, ∀ᶠ h in 𝓝 (0 : Point 2),
      T (u (x,h)) j = mean j (fun t => W [] (p t + h)))
    (hlow : P (u (x,0)) = w.low) :
    EndTrace.data (s+1) T u frame C (fun a => P (u (a,0))) x = (w.C,w.low,w.Z) := by
  have hlast := ordered_trace T hu p d hd v hv hc hp ht W hw hW hper hbase
  have hZ : tower (frame x) (collar T u x) (s+1) [] = w.Z := by
    have e : endpoint (s+1) (tower (frame x) (collar T u x) (s+1) []) =
        endpoint (s+1) w.Z := by
      rw [hlast,w.terminal]
      simp only [Circle.mode,touch]
    apply lp.ext
    funext j
    have hh := congrArg (fun z : ℂ => (stripBracket j ^ (s+1)) • z) (congrFun e j)
    simpa only [endpoint,smul_inv_smul₀ (pow_pos (stripBracket_pos' j) (s+1)).ne'] using hh
  exact Prod.ext hc₀ (Prod.ext hlow hZ)

namespace Coordinates
open Energy
variable {Ω : Set Plane} {L : ℝ} {b : Coordinates (2*L)} {d : ℝ × Angle → Plane}

def endRead (Ω : Set Plane) (hT : 0 < 2*L) (b : Coordinates (2*L)) (c : ℂ) :
    Energy.H Ω →L[ℝ] StripEndpoint :=
  c • terminal hT (b.sources Ω)

def lowRead (Ω : Set Plane) (hT : 0 < 2*L) (b : Coordinates (2*L)) (c : ℂ) (s K : ℕ) :
    Energy.H Ω →L[ℝ] StripPacked (2*L) :=
  c • finiteModes hT s K (b.sources Ω)

theorem end_read (h : Collar b Ω d) (u : Energy.H Ω) {U : Function2}
    (hc : ContinuousOn (Function.uncurry U) (Ioc 0 (2*L) ×ˢ univ))
    (hp : ∀ x ∈ Ioc 0 (2*L), Function.Periodic (U x) (2*π))
    (hv : Slices (2*L) (b.values Ω u) U) (c : ℂ) (j : ℤ) :
    endRead Ω h.pos b c u j = mean j (fun t => c * U (2*L) t) := by
  rw [mean_mul]
  exact congrArg (c * ·) (terminal_eq h u hc hp hv j)

theorem low_read (h : Collar b Ω d) (u : Energy.H Ω) {U : Function2}
    (hc : ContinuousOn (Function.uncurry U) (Ioc 0 (2*L) ×ˢ univ))
    (hp : ∀ x ∈ Ioc 0 (2*L), Function.Periodic (U x) (2*π))
    (hv : Slices (2*L) (b.values Ω u) U) (hz : ∀ t, U 0 t = 0)
    (c : ℂ) {s K : ℕ} {hL : 0 < L} {hs : 1 ≤ s}
    (w : Chart hL hs K) (hw : ∀ x ∈ Icc 0 (2*L), ∀ t, w.U x t = c * U x t) :
    lowRead Ω h.pos b c (s+1) K u = w.low := by
  apply raw_ext (s+1)
  intro j x hx
  change raw (s+1) (c • finiteModes h.pos (s+1) K (b.sources Ω) u) j x = _
  rw [raw_smul,low_eq h u hc hp hv hz (s+1) K j hx,w.measured j hx]
  simp only [stripLower,mode,show w.U x = fun t => c * U x t from funext (hw x hx),mean_mul]
  split <;> simp

end Coordinates
end Rotating.TraceReader
#print axioms Rotating.TraceReader.from_values
#print axioms Rotating.TraceReader.Coordinates.end_read
#print axioms Rotating.TraceReader.Coordinates.low_read
