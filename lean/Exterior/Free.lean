import Exterior.BaseTwo
import Exterior.Raise

noncomputable section
namespace Rotating
open MeasureTheory Real

def stepC : ℂ := -1 / (2 * (π:ℂ))

def greenData : ℕ → (ℝ → ℂ) × (ℝ → ℂ) × ℂ
  | 0 | 1 => 0
  | 2 => (cyl stepC, cylD stepC, stepC * FPW.hankelGamma)
  | 3 => let c := 1/(4*(π:ℂ))
         (spherical c, sphereD c, c)
  | n+4 =>
      let p := greenData (n+2)
      (nextG stepC p.2.1, nextD stepC (n+2) p.1 p.2.1, stepC * Complex.I * p.2.2)

def green (n : ℕ) := (greenData n).1
def greenD (n : ℕ) := (greenData n).2.1
def greenAmp (n : ℕ) := (greenData n).2.2

theorem profile (n : ℕ) (hn : 2 ≤ n) : Profile n (green n) (greenD n) (greenAmp n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 => omega
    | 2 => exact Profile.cylinder stepC
    | 3 => exact Profile.sphere _
    | j+4 => exact (ih (j+2) (by omega) (by omega)).raise stepC

theorem physical_tail {n : ℕ} (hn : 2 ≤ n)
    {μ : Measure (Point n)} {f u : Wave n}
    (hf : Integrable f μ) {M : ℝ} (hm : 0 ≤ M) (hy : ∀ᵐ y ∂μ, ‖y‖ ≤ M)
    {R : ℝ} (he : ∀ x : Point n, R < ‖x‖ → u x = ∫ y, f y * green n ‖x-y‖ ∂μ) :
    outgoing 1 u ∧ far 1 u (sourceFar μ f (greenAmp n)) := by
  obtain ⟨_,s⟩ := (profile n hn).tail
  exact same_tail he (s.radiates (by omega) hf hm hy)

def angularArea : ℕ → ℝ
  | 0 | 1 | 2 => 0
  | 3 => 2
  | 4 => 2*π
  | n+5 => 2*π*angularArea (n+3)/(n+1:ℝ)

theorem green_data : RadialData angularArea green where
  circle := rfl
  area := by
    intro n hn
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [show 3+j=j+3 by omega,show j+3-2=j+1 by omega]
    change ((j+1 : ℕ) : ℝ) * angularArea (j+5) = _
    rw [angularArea]
    push_cast
    field_simp
  deriv := by
    intro n hn r hr
    have h := (profile n hn).first r hr
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [show 2+j=j+2 by omega] at *
    convert! h using 1
    change -2 * (π:ℂ) * r * (stepC * greenD (j+2) r / r) = _
    have hp := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hr' := Complex.ofReal_ne_zero.mpr hr.ne'
    unfold stepC
    field_simp

end Rotating
