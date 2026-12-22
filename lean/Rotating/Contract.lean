import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Connected.PathConnected

/-! The physical statement, independent of the construction. -/
noncomputable section
namespace Rotating
open Set
open scoped RealInnerProductSpace

abbrev Point (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Wave (n : ℕ) := Point n → ℂ
variable {n : ℕ}

def regular (V : Set (Point n)) : Prop :=
  ∀ x ∈ frontier V, ∃ φ : Point n → ℝ, AnalyticAt ℝ φ x ∧ φ x = 0 ∧
    fderiv ℝ φ x ≠ 0 ∧ ∃ r : ℝ, 0 < r ∧
      ∀ y ∈ Metric.ball x r, (y ∈ V ↔ φ y < 0) ∧ (y ∈ frontier V ↔ φ y = 0)

def component (V : Set (Point n)) : Prop :=
  IsOpen V ∧ IsConnected V ∧ Bornology.IsBounded V ∧ regular V ∧
    Nonempty (V ≃ₜ (Metric.ball (0 : Point 2) 1 × Metric.sphere (0 : Point (n-1)) 1))

def admissible (D : Set (Point n)) : Prop :=
  IsConnected (closure D)ᶜ ∧ IsOpen D ∧
  ∃ m : ℕ, ∃ V : Fin m → Set (Point n), (⋃ i, V i) = D ∧
    (∀ i, component (V i)) ∧
    ∀ i j, i ≠ j → Disjoint (closure (V i)) (closure (V j))

def total (k : ℝ) (d : Point n) (s : Wave n) (x : Point n) :=
  Complex.exp (Complex.I * ((k * inner ℝ d x : ℝ) : ℂ)) + s x

def lap (u : Wave n) (x : Point n) : ℂ :=
  ∑ i : Fin n, fderiv ℝ (fun y => fderiv ℝ u y (EuclideanSpace.single i 1)) x
    (EuclideanSpace.single i 1)

def weight (n : ℕ) (r : ℝ) := r ^ (((n : ℝ) - 1) / 2)

def outgoing (k : ℝ) (s : Wave n) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ r ≥ R, ∀ e : Point n, ‖e‖ = 1 →
    weight n r * ‖deriv (fun t : ℝ => s (t • e)) r -
      Complex.I * (k : ℂ) * s (r • e)‖ < ε

def far (k : ℝ) (s F : Wave n) : Prop :=
  ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ r ≥ R, ∀ e : Point n, ‖e‖ = 1 →
    ‖(weight n r : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (r : ℂ)) *
      s (r • e) - F e‖ ≤ C / r

def solves (k : ℝ) (d : Point n) (D : Set (Point n)) (s F : Wave n) : Prop :=
  let u := total k d s
  ContinuousOn u Dᶜ ∧ (∀ x ∈ frontier D, u x = 0) ∧
    ContDiffOn ℝ 2 u (closure D)ᶜ ∧
    (∀ x ∈ (closure D)ᶜ, lap u x + (k : ℂ)^2 * u x = 0) ∧ outgoing k s ∧ far k s F

def collision (k : ℝ) (d : Point n) : Prop :=
  ∃ D E s F, admissible D ∧ admissible E ∧ D.Nonempty ∧ E.Nonempty ∧
    D ⊂ E ∧ closure D ⊂ closure E ∧ solves k d D s F ∧ solves k d E s F

def answer : Prop := ∀ n : ℕ, 3 ≤ n → ∀ k : ℝ, 0 < k →
  ∀ d : Point n, ‖d‖ = 1 → collision k d

def uniqueAt (k : ℝ) (d : Point n) : Prop :=
  ∀ D E s t F G, admissible D → admissible E → solves k d D s F → solves k d E t G →
    (∀ e, ‖e‖ = 1 → F e = G e) → D = E

theorem collision.refutes {k : ℝ} {d : Point n} (h : collision k d) : ¬ uniqueAt k d := by
  obtain ⟨D,E,s,F,hD,hE,_,_,hne,_,hs,ht⟩ := h
  exact fun hu => hne.2 (hu D E s s F F hD hE hs ht fun _ _ => rfl).ge

theorem solves.restrict {k : ℝ} {d : Point n} {D E : Set (Point n)} {s F : Wave n}
    (h : solves k d D s F) (sub : D ⊆ E) (wall : ∀ x ∈ frontier E, total k d s x = 0) :
    solves k d E s F := by
  obtain ⟨hc,_,hd,hp,ho,hf⟩ := h
  have he : (closure E)ᶜ ⊆ (closure D)ᶜ := compl_subset_compl.mpr (closure_mono sub)
  exact ⟨hc.mono (compl_subset_compl.mpr sub),wall,hd.mono he,fun x hx => hp x (he hx),ho,hf⟩

end Rotating

