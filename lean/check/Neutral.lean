import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Connected.LocPathConnected
import Mathlib.Topology.UniformSpace.UniformConvergence

/-! A scattering question formulated using Mathlib alone. -/
noncomputable section
namespace ScatteringTest
open Set Filter Topology Metric Laplacian
open scoped InnerProductSpace RealInnerProductSpace

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Direction (n : ℕ) := ↥(sphere (0 : Space n) 1)
variable {n : ℕ}

def smoothWall (D : Set (Space n)) : Prop :=
  ∀ x ∈ frontier D, ∃ h : Space n → ℝ, AnalyticAt ℝ h x ∧ h x = 0 ∧
    fderiv ℝ h x ≠ 0 ∧ ∀ᶠ y in 𝓝 x, (h y < 0 ↔ y ∈ D) ∧ (h y = 0 ↔ y ∈ frontier D)

def obstacle (D : Set (Space n)) : Prop :=
  D.Nonempty ∧ IsOpen D ∧ IsCompact (closure D) ∧ smoothWall D ∧
  IsPathConnected (closure D)ᶜ ∧ ∃ m : ℕ, 0 < m ∧ ∃ V : Fin m → Set (Space n),
    D = ⋃ i, V i ∧
    (∀ i, IsOpen (V i) ∧ IsConnected (V i) ∧ Bornology.IsBounded (V i) ∧
      smoothWall (V i) ∧ Nonempty (V i ≃ₜ (ball (0 : Space 2) 1 × Direction (n-1)))) ∧
    Pairwise (fun i j => Disjoint (closure (V i)) (closure (V j)))

def incident (k : ℝ) (d : Direction n) (x : Space n) : ℂ :=
  Complex.exp (Complex.I * k * (inner ℝ (d : Space n) x : ℂ))

def radiates (k : ℝ) (s : Space n → ℂ) : Prop :=
  TendstoUniformly (fun (r : ℝ) (e : Direction n) =>
    (r ^ (((n : ℝ) - 1)/2)) • (fderiv ℝ s (r • (e : Space n)) e.val -
      Complex.I * k * s (r • (e : Space n)))) (fun _ => 0) atTop

def profile (k : ℝ) (s : Space n → ℂ) (F : Direction n → ℂ) : Prop :=
  Continuous F ∧ TendstoUniformly (fun (r : ℝ) (e : Direction n) =>
    (r ^ (((n : ℝ) - 1)/2)) •
      (Complex.exp (-Complex.I * k * r) * s (r • (e : Space n)))) F atTop

def soundSoft (k : ℝ) (d : Direction n) (D : Set (Space n))
    (s : Space n → ℂ) (F : Direction n → ℂ) : Prop :=
  let u := incident k d + s
  ContinuousOn s Dᶜ ∧ ContDiffOn ℝ 2 s (closure D)ᶜ ∧
    (∀ x ∈ (closure D)ᶜ, (Δ u) x + (k : ℂ)^2 * u x = 0) ∧
    (∀ x ∈ frontier D, u x = 0) ∧ radiates k s ∧ profile k s F

def uniqueness (k : ℝ) (d : Direction n) : Prop :=
  ∀ D E s t F G, obstacle D → obstacle E → soundSoft k d D s F → soundSoft k d E t G →
    (∀ e, F e = G e) → closure D = closure E

def counterexamples : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ k : ℝ, 0 < k → ∀ d : Direction n,
    ∃ D E s F, obstacle D ∧ obstacle E ∧ D ⊂ E ∧ closure D ⊂ closure E ∧
      soundSoft k d D s F ∧ soundSoft k d E s F

theorem fails_at_each (h : counterexamples) (hn : 3 ≤ n) (k : ℝ) (hk : 0 < k)
    (d : Direction n) : ¬ uniqueness k d := by
  obtain ⟨D,E,s,F,hD,hE,_,hne,hs,ht⟩ := h n hn k hk d
  exact fun hu => hne.2 (hu D E s s F F hD hE hs ht (fun _ => rfl)).ge

end ScatteringTest
