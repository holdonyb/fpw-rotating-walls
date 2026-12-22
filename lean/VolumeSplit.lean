import AxisField
import Mathlib.Analysis.SpecialFunctions.PolarCoord

noncomputable section
namespace Rotating
open MeasureTheory Set
variable {n : ℕ}

def splitPoint (n : ℕ) : Point (n+1) ≃ᵐ ℝ × Point n :=
  ((MeasurableEquiv.toLp 2 (Fin (n+1) → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0)).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin n → ℝ)))

theorem splitPoint_apply (x : Point (n+1)) : splitPoint n x = (x 0,transverse x) := by
  apply Prod.ext rfl
  ext i
  change x (Fin.succAbove 0 i) = x i.succ
  rw [Fin.succAbove_zero]

theorem splitPoint_volume (n : ℕ) : MeasurePreserving (splitPoint n) := by
  have h := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n+1))).trans
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0)
  exact h.trans ((MeasurePreserving.id (volume : Measure ℝ)).prod
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).symm)

theorem split_integral (F : ℝ → Point n → ℂ)
    (hi : Integrable (fun x : Point (n+1) => F (x 0) (transverse x))) :
    (∫ x : Point (n+1), F (x 0) (transverse x)) = ∫ a, ∫ b, F a b := by
  let f := Function.uncurry F
  have h : Integrable f ((volume : Measure ℝ).prod (volume : Measure (Point n))) := by
    apply ((splitPoint_volume n).integrable_comp_emb (splitPoint n).measurableEmbedding).mp
    simpa only [Function.comp_def,splitPoint_apply,f,Function.uncurry] using hi
  have eq := (splitPoint_volume n).integral_comp' f
  simp only [splitPoint_apply] at eq
  exact eq.trans (integral_prod f h)

theorem norm_integral (hn : 1 ≤ n) (f : ℝ → ℂ) :
    (∫ x : Point n, f ‖x‖) =
      (angularArea (n+2) : ℂ) * ∫ r in Ioi (0:ℝ), (r:ℂ)^(n-1) * f r := by
  haveI : NeZero n := ⟨by omega⟩
  rw [integral_fun_norm_addHaar,← real_area n hn,Measure.toSphere_real_apply_univ]
  simp only [finrank_euclideanSpace,Fintype.card_fin,Complex.real_smul,Complex.ofReal_pow,
    Complex.ofReal_mul,Complex.ofReal_natCast,nsmul_eq_mul,mul_assoc]

theorem sliced_volume (hn : 1 ≤ n) (g : ℝ → ℝ → ℂ)
    (hi : Integrable (fun x : Point (n+1) => g (x 0) ‖transverse x‖)) :
    (∫ x : Point (n+1), g (x 0) ‖transverse x‖) =
      (angularArea (n+2):ℂ) *
        ∫ a, ∫ r in Ioi (0:ℝ), (r:ℂ)^(n-1) * g a r := by
  rw [split_integral (fun a b => g a ‖b‖) hi]
  simp_rw [norm_integral hn]
  rw [integral_const_mul]

end Rotating
#print axioms Rotating.sliced_volume
