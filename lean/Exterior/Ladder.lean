import Exterior.Radiation

noncomputable section
namespace Rotating
open Real Filter Topology
variable {n : ℕ} {G D : ℝ → ℂ} {A c : ℂ} {B T r : ℝ}

def nextG (c : ℂ) (D : ℝ → ℂ) (r : ℝ) := c * D r / r
def nextD (c : ℂ) (n : ℕ) (G D : ℝ → ℂ) (r : ℝ) :=
  c * (-G r - n * D r / r) / r

def odeR (n : ℕ) (G D : ℝ → ℂ) (r : ℝ) :=
  -G r - ((n:ℂ)-1) * D r / r

structure Profile (n : ℕ) (G D : ℝ → ℂ) (A : ℂ) : Prop where
  tail : ∃ B, ScalarTail n G D A B 1
  first : ∀ r : ℝ, 0 < r → HasDerivAt G (D r) r
  second : ∀ r : ℝ, 0 < r → HasDerivAt D (odeR n G D r) r

theorem Profile.raise_deriv (h : Profile n G D A) (c : ℂ) (hr : 0 < r) :
    HasDerivAt (nextG c D) (nextD c n G D r) r ∧
    HasDerivAt (nextD c n G D) (odeR (n+2) (nextG c D) (nextD c n G D) r) r := by
  have h1 := h.first r hr
  have h2 := h.second r hr
  have hid := (hasDerivAt_id' r).ofReal_comp
  have hp := Complex.ofReal_ne_zero.mpr hr.ne'
  constructor
  · convert! ((h2.const_mul c).div hid hp) using 1
    unfold nextD odeR
    push_cast
    field_simp
    ring
  · have h3 := (h2.const_mul (n:ℂ)).div hid hp
    convert! ((h1.neg.sub h3).const_mul c).div hid hp using 1
    simp only [Pi.sub_apply,Pi.neg_apply,Pi.div_apply]
    unfold odeR nextG nextD
    push_cast
    field_simp
    ring

theorem weight_raise (n : ℕ) (hr : 0 < r) : weight (n+2) r = weight n r * r := by
  unfold weight
  push_cast
  rw [show ((n:ℝ)+2-1)/2 = ((n:ℝ)-1)/2 + 1 by ring, Real.rpow_add hr,Real.rpow_one]

theorem ScalarTail.slope_bound (h : ScalarTail n G D A B T) (hr : T ≤ r) :
    weight n r * ‖D r‖ ≤ 2*B := by
  have h1 := h.large.trans hr
  have hw : 0 ≤ weight n r := by have : 0 < r := by linarith
                                 unfold weight; positivity
  have h2 := mul_le_mul_of_nonneg_left (norm_le_norm_sub_add (D r) (Complex.I * G r)) hw
  rw [norm_mul,Complex.norm_I,one_mul,mul_add] at h2
  linarith [(h.slope r hr).trans (div_le_self h.const h1),h.field r hr]

theorem Profile.sphere (A : ℂ) : Profile 3 (spherical A) (sphereD A) A := by
  have h1 (r : ℝ) (hr : 0 < r) : HasDerivAt (spherical A) (sphereD A r) r := by
    have hp := Complex.ofReal_ne_zero.mpr hr.ne'
    have hid := (hasDerivAt_id' r).ofReal_comp
    have he := ((hid.const_mul Complex.I).cexp.const_mul A).div hid hp
    convert! he using 1
    unfold sphereD spherical
    simp only [Complex.ofReal_one,mul_one]
    field_simp
  refine ⟨⟨_,sphere_tail A⟩,h1,?_⟩
  intro r hr
  have h := h1 r hr
  have hp := Complex.ofReal_ne_zero.mpr hr.ne'
  convert! (h.const_mul Complex.I).sub (h.div (hasDerivAt_id' r).ofReal_comp hp) using 1
  unfold odeR sphereD
  norm_num
  field_simp
  ring_nf
  simp [pow_two,Complex.I_mul_I]
  ring

end Rotating
