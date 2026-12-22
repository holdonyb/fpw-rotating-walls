import Exterior.Radial

noncomputable section
namespace Rotating
open Filter Real Topology
variable {n : ℕ} {e y : Point n} {M r : ℝ}
variable {G D : ℝ → ℂ} {A : ℂ} {B T : ℝ}

def raySlope (D : ℝ → ℂ) (e y : Point n) (r : ℝ) :=
  (speed e y r : ℂ) * D (rangeTo e y r)

def planeAmp (A : ℂ) (e y : Point n) := cisR (-inner ℝ e y) * A

theorem ScalarTail.ray_deriv (s : ScalarTail n G D A B T) (he : ‖e‖ = 1)
    (hd : T ≤ rangeTo e y r) :
    HasDerivAt (fun t => G (rangeTo e y t)) (raySlope D e y r) r := by
  have hh := (s.deriv _ hd).scomp r
    (range_deriv he (lt_of_lt_of_le zero_lt_one (s.large.trans hd)))
  simpa only [raySlope,Complex.real_smul,Function.comp_def] using! hh

theorem ScalarTail.shift_slope (s : ScalarTail n G D A B T)
    (h : RangeBounds e y M r) (hd : T ≤ rangeTo e y r)
    (hr : 0 < r) (hw : weight n r / weight n (rangeTo e y r) ≤ 2) :
    weight n r * ‖raySlope D e y r - Complex.I * G (rangeTo e y r)‖ ≤
      2*(2*B+4*M*B)/r := by
  let d := rangeTo e y r
  let v := speed e y r
  let w := weight n d
  have hp : 0 < d := h.pos
  have hB := s.const
  have hw0 : 0 < w := by unfold w weight; positivity
  have hwr : weight n r ≤ 2*w := (div_le_iff₀ hw0).mp hw
  have hde : raySlope D e y r - Complex.I * G d =
      (v:ℂ) * (D d - Complex.I * G d) + ((v-1:ℝ):ℂ) * (Complex.I * G d) := by
    unfold raySlope v d
    push_cast
    ring
  have hs : w * ‖raySlope D e y r - Complex.I * G d‖ ≤ (2*B+4*M*B)/r := by
    rw [hde]
    apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) hw0.le).trans
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs,norm_mul,Complex.norm_I,one_mul]
    have h1 : w * ‖D d - Complex.I * G d‖ ≤ 2*B/r := by
      apply (s.slope d hd).trans
      rw [div_le_div_iff₀ hp hr]
      nlinarith [mul_le_mul_of_nonneg_left (show r/2 ≤ d from h.lower) hB]
    have h2 : w * ‖G d‖ ≤ B := s.field d hd
    have h3 : |v| ≤ 1 := h.speed_unit
    have h4 : |v-1| ≤ 4*M/r := h.speed_error
    calc
      _ = |v| * (w * ‖D d - Complex.I * G d‖) + |v-1| * (w * ‖G d‖) := by ring
      _ ≤ 1 * (2*B/r) + (4*M/r) * B :=
        add_le_add (mul_le_mul h3 h1 (by positivity) zero_le_one)
          (mul_le_mul h4 h2 (by positivity) ((abs_nonneg _).trans h4))
      _ = _ := by ring
  exact (mul_le_mul_of_nonneg_right hwr (norm_nonneg _)).trans
    (by rw [mul_assoc, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hs (by norm_num))

theorem ScalarTail.shift_field (s : ScalarTail n G D A B T)
    (h : RangeBounds e y M r) (hd : T ≤ rangeTo e y r) (hr : 0 < r)
    {C : ℝ} (hw : |weight n r / weight n (rangeTo e y r) - 1| ≤ C/r) :
    ‖(weight n r : ℂ) * cisR (-r) * G (rangeTo e y r) - planeAmp A e y‖ ≤
      (C*B+2*B+2*M^2*‖A‖)/r := by
  let d := rangeTo e y r
  let u := inner ℝ e y
  let q := weight n r / weight n d
  let z := (weight n d:ℂ) * cisR (-d) * G d
  have hp : 0 < d := h.pos
  have hwd : 0 < weight n d := by unfold weight; positivity
  have hB := s.const
  have hz : ‖z‖ ≤ B := by
    unfold z
    rw [norm_mul,norm_mul,cisNorm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hwd]
    exact s.field d hd
  have he : (weight n r:ℂ) * cisR (-r) * G d - planeAmp A e y =
      (((q-1:ℝ):ℂ)*z+(z-A))*cisR (d-r) + (cisR (d-r) - cisR (-u))*A := by
    have hwq : (q:ℂ) * weight n d = weight n r := by
      rw [← Complex.ofReal_mul]; unfold q; rw [div_mul_cancel₀ _ hwd.ne']
    have hc : cisR (-d) * cisR (d-r) = cisR (-r) := by
      rw [← cisAdd,show -d+(d-r) = -r by ring]
    rw [Complex.ofReal_sub,Complex.ofReal_one]
    unfold z planeAmp u
    rw [← hwq,← hc]
    ring
  have h1 : ‖z-A‖ ≤ 2*B/r := by
    apply (s.expansion d hd).trans
    rw [div_le_div_iff₀ hp hr]
    nlinarith [mul_le_mul_of_nonneg_left (show r/2 ≤ d from h.lower) hB]
  have h2 : ‖cisR (d-r) - cisR (-u)‖ ≤ 2*M^2/r := by
    apply (cisDist _ _).trans
    rw [show d-r- -u = d-(r-u) by ring]
    exact h.phase
  change ‖(weight n r:ℂ)*cisR (-r)*G d - _‖ ≤ _
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_mul,cisNorm,mul_one,norm_mul]
  apply (add_le_add (norm_add_le _ _) (mul_le_mul_of_nonneg_right h2 (norm_nonneg A))).trans
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (add_le_add (add_le_add (mul_le_mul hw hz (norm_nonneg _) ((abs_nonneg _).trans hw))
    h1) le_rfl).trans (le_of_eq (by ring))

end Rotating
