import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The transport of the angular weight under a two-dimensional descent. -/
noncomputable section
namespace Rotating

def step (m : ℕ) (p : ℝ → ℝ) (u : ℝ) :=
  (1 - 2*u)*p u + 2*u*(1-u)/(m:ℝ)*deriv p u

@[simp] theorem step_zero (m : ℕ) (p : ℝ → ℝ) : step m p 0 = p 0 := by
  simp [step]

theorem step_one (m : ℕ) (u : ℝ) : step m (fun _ => 1) u = 1 - 2*u := by
  simp [step]

/-- Write b(t)=t sqrt(1-u(t)), u(t)=t²/H². The scaled derivative
avoids any need to define negative powers at the endpoint in dimension five. -/
theorem angular_weight_derivative {m : ℕ} (hm : 0 < m)
    {b u p : ℝ → ℝ} {t db du : ℝ}
    (hb : HasDerivAt b db t) (hu : HasDerivAt u du t)
    (hp : DifferentiableAt ℝ p (u t))
    (h1 : b t * db = t * (1 - 2*u t))
    (h2 : b t ^ 2 * du = 2*t*u t*(1-u t)) :
    b t * deriv (fun x => b x ^ m * p (u x)) t =
      m * b t ^ (m-1) * t * step m p (u t) := by
  have hn : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have h := ((hb.pow m).mul (hp.hasDerivAt.comp t hu)).deriv
  change deriv (fun x => b x ^ m * p (u x)) t = _ at h
  rw [h]
  have hpow : b t ^ m = b t ^ (m-1) * b t := by
    rw [← pow_succ, Nat.sub_add_cancel hm]
  simp only [Pi.pow_apply, Function.comp_apply, hpow]
  calc
    _ = m * b t ^ (m-1) * (b t * db) * p (u t) +
        b t ^ (m-1) * (b t ^ 2 * du) * deriv p (u t) := by ring
    _ = _ := by rw [h1,h2]; unfold step; field_simp

inductive Generated : (ℝ → ℝ) → Prop where
  | one : Generated (fun _ => 1)
  | next {p} (m : ℕ) (hp : Generated p) : Generated (step m p)

theorem Generated.normalized {p : ℝ → ℝ} (h : Generated p) : p 0 = 1 := by
  induction h with
  | one => rfl
  | next m _ ih => exact (step_zero m _).trans ih

/-- Reduction for arbitrary dimensions. The analytic base estimates and
the integrated recurrence are separate hypotheses. -/
theorem descent (P : ℕ → (ℝ → ℝ) → Prop)
    (three : ∀ p, Generated p → P 3 p)
    (four : ∀ p, Generated p → P 4 p)
    (lower : ∀ n, 3 ≤ n → ∀ p, Generated p → P n (step (n-2) p) → P (n+2) p)
    (n : ℕ) (hn : 3 ≤ n) (p : ℝ → ℝ) (hp : Generated p) : P n p := by
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases h3 : n = 3
    · subst n; exact three p hp
    by_cases h4 : n = 4
    · subst n; exact four p hp
    have ha : 3 ≤ n-2 := by omega
    have r := lower (n-2) ha p hp (ih (n-2) (by omega) ha (step (n-2-2) p) (Generated.next _ hp))
    rwa [Nat.sub_add_cancel (by omega : 2 ≤ n)] at r

end Rotating


