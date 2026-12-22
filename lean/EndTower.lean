import EndAlgebra
import EndRaise
import Exterior.Mixed

noncomputable section
namespace Rotating.EndTrace
open FPW FPW.StripPacked Filter Topology

abbrev Index := List (Fin 2)
abbrev Frame := ℕ → Fin 2 → StripEndpoint
abbrev Samples := Index → StripEndpoint

def prodR (q : ℕ) : StripEndpoint →L[ℝ] StripEndpoint →L[ℝ] StripEndpoint :=
  (ContinuousLinearMap.restrictScalarsL ℂ StripEndpoint StripEndpoint ℝ ℝ).comp
    ((multiply q).restrictScalars ℝ)

theorem prodR_value (q : ℕ) (a b : StripEndpoint) :
    endpoint q (prodR q a b) = coeff q a b := times_decode q a b

def tower (g : Frame) (z : Samples) : ℕ → Index → StripEndpoint
  | 0, ν => z ν
  | q+1, ν => integration (tower g z q ν +
      (prodR q (g q 0) (tower g z q (0::ν)) + prodR q (g q 1) (tower g z q (1::ν))))

/-- Only the order-zero Fourier data and the tangential chain rule
are needed. No Hˢ estimate on the output is assumed. -/
theorem tower_coeff {s : ℕ} {g : Frame} {z : Samples} {Z : Index → ℤ → ℂ}
    (base : ∀ ν : Index, ν.length ≤ s → endpoint 0 (z ν) = Z ν)
    (chain : ∀ q (ν : Index), q + ν.length < s → ∀ n : ℤ,
      (∑' k, tangent q (g q 0) k * Z (0::ν) (n-k)) +
      (∑' k, tangent q (g q 1) k * Z (1::ν) (n-k)) =
        Complex.I * n * Z ν n)
    (q : ℕ) (ν : Index) (hle : q + ν.length ≤ s) :
    endpoint q (tower g z q ν) = Z ν := by
  induction q generalizing ν with
  | zero => exact base ν (by omega)
  | succ q ih =>
    rw [tower]
    apply recover _ _ (ih ν (by omega))
    intro n
    simp only [endpoint_add,prodR_value,coeff,ih (0::ν) (by simp; omega),
      ih (1::ν) (by simp; omega)]
    exact chain q ν (by omega) n

variable {X U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]

theorem tower_analytic {s : ℕ} {x : X} {g : X → Frame} {z : X → Samples}
    (hg : ∀ q, q < s → ∀ i, AnalyticAt ℝ (fun a => g a q i) x)
    (hz : ∀ ν : Index, ν.length ≤ s → AnalyticAt ℝ (fun a => z a ν) x)
    (q : ℕ) (ν : Index) (hle : q + ν.length ≤ s) :
    AnalyticAt ℝ (fun a => tower (g a) (z a) q ν) x := by
  induction q generalizing ν with
  | zero => exact hz ν (by omega)
  | succ q ih =>
    have h (i : Fin 2) := ((prodR q).analyticAt_bilinear _).comp₂
      (hg q (by omega) i) (ih (i::ν) (by simp; omega))
    exact (integration.analyticAt _).comp ((ih ν (by omega)).add ((h 0).add (h 1)))

def translated (u : X × Point 2 → U) : Index → X × Point 2 → U
  | [], a => u a
  | i::ν, a => fderiv ℝ (translated u ν) a (0, EuclideanSpace.single i 1)

theorem translated_analytic {x : X} {u : X × Point 2 → U}
    (hu : AnalyticAt ℝ u (x,0)) (ν : Index) :
    AnalyticAt ℝ (translated u ν) (x,0) := by
  induction ν with
  | nil => exact hu
  | cons i ν ih =>
    let L := ContinuousLinearMap.apply ℝ U
      ((0 : X), (EuclideanSpace.single i 1 : Point 2))
    exact (L.analyticAt _).comp ih.fderiv

def collar (T : U →L[ℝ] StripEndpoint) (u : X × Point 2 → U) (x : X) : Samples :=
  fun ν => T (translated u ν (x,0))

theorem collar_analytic {s : ℕ} {x : X} {g : X → Frame} {u : X × Point 2 → U}
    (hg : ∀ q, q < s → ∀ i, AnalyticAt ℝ (fun a => g a q i) x)
    (hu : AnalyticAt ℝ u (x,0)) (T : U →L[ℝ] StripEndpoint) :
    AnalyticAt ℝ (fun a => tower (g a) (collar T u a) s []) x := by
  apply tower_analytic hg _ _ _ (by simp)
  intro ν _
  have h : AnalyticAt ℝ (fun a : X => (a,(0:Point 2))) x :=
    analyticAt_id.prod analyticAt_const
  exact (T.analyticAt _).comp ((translated_analytic hu ν).comp (f := fun a : X => (a,(0:Point 2))) h)

end Rotating.EndTrace
#print axioms Rotating.EndTrace.collar_analytic
#print axioms Rotating.EndTrace.tower_coeff