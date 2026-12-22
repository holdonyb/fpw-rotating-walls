import Exterior.Pole
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Constructions.HaarToSphere

noncomputable section
namespace Rotating
open MeasureTheory Real Filter Topology

theorem area_gamma (n : ℕ) (hn : 1 ≤ n) :
    angularArea (n+2) = 2 * (√π)^n / Gamma ((n:ℝ)/2) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => omega
    | 1 =>
      norm_num [angularArea, Gamma_one_half_eq]
      field_simp
    | 2 => norm_num [angularArea, Real.sq_sqrt pi_pos.le, Gamma_one]
    | j+3 =>
      have he := ih (j+1) (by omega) (by omega)
      change angularArea (j+5) = _
      rw [angularArea,show angularArea (j+3) = _ from he,
        show ((↑(j+3 : ℕ) : ℝ) / 2) = (↑(j+1 : ℕ) : ℝ)/2 + 1 by push_cast;ring,
        Gamma_add_one (by positivity),show j+3=j+1+2 by omega,pow_add _ (j+1) 2,sq_sqrt pi_pos.le]
      push_cast
      field_simp

theorem real_area (n : ℕ) (hn : 1 ≤ n) :
    (volume : Measure (Point n)).toSphere.real Set.univ = angularArea (n+2) := by
  haveI : NeZero n := ⟨by omega⟩
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hg := Gamma_pos_of_pos (show 0 < (n:ℝ)/2 + 1 by positivity)
  rw [Measure.toSphere_real_apply_univ,finrank_euclideanSpace,Fintype.card_fin,measureReal_def,
    EuclideanSpace.volume_ball,Fintype.card_fin,ENNReal.ofReal_one,one_pow,one_mul,
    ENNReal.toReal_ofReal (by positivity),area_gamma n hn,Gamma_add_one (by positivity)]
  field_simp

theorem green_flux (n : ℕ) (hn : 2 ≤ n) :
    Tendsto (fun r : ℝ => (((volume : Measure (Point n)).toSphere.real Set.univ : ℝ):ℂ)
      * (r:ℂ)^(n-1) * greenD n r) (𝓝[>] 0) (𝓝 (-1)) := by
  rw [real_area n (by omega)]
  exact (green_unit_pole n hn).2

end Rotating
#print axioms Rotating.green_flux