import Rotating.Critical

noncomputable section
namespace Rotating.EndTrace
open FPW FPW.StripPacked

def symbol (n : ℤ) : ℂ := 1 + Complex.I * n
def phase (n : ℤ) : ℂ := stripBracket n / symbol n

theorem symbol_norm (n : ℤ) : ‖symbol n‖ = stripBracket n := by
  rw [Complex.norm_def,stripBracket,stripFreq_eq,sq_abs,Complex.normSq_apply]
  simp [symbol,pow_two]

theorem symbol_ne (n : ℤ) : symbol n ≠ 0 :=
  norm_pos_iff.mp (by rw [symbol_norm]; exact stripBracket_pos' n)

theorem phase_norm (n : ℤ) : ‖phase n‖ = 1 := by
  rw [phase,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (stripBracket_nonneg n),
    symbol_norm,div_self (stripBracket_pos' n).ne']

def advance (a : StripEndpoint) : StripEndpoint := by
  refine ⟨fun n => phase n * a n, ?_⟩
  apply (memℓp_gen_iff (p := 2) (by norm_num)).mpr
  have h := (memℓp_gen_iff (p := 2) (by norm_num)).mp (lp.memℓp a)
  simpa only [norm_mul,phase_norm,one_mul] using h

theorem advance_norm (a : StripEndpoint) : ‖advance a‖ = ‖a‖ := by
  rw [← endpoint_norm 0,← endpoint_norm 0 a]
  simp only [endpoint_column]
  have h (n : ℤ) : ‖advance a n‖ = ‖a n‖ := by
    change ‖phase n * a n‖ = _
    rw [norm_mul,phase_norm,one_mul]
  simp only [h]

def integration : StripEndpoint →L[ℝ] StripEndpoint :=
  LinearMap.mkContinuous
    ({ toFun := advance
       map_add' := by
         intro a b
         apply lp.ext
         funext n
         exact mul_add (phase n) (a n) (b n)
       map_smul' := by
         intro c a
         apply lp.ext
         funext n
         change phase n * (c • a n) = c • (phase n * a n)
         simp [Complex.real_smul,mul_left_comm] } : StripEndpoint →ₗ[ℝ] StripEndpoint)
    1 (fun x => by rw [one_mul]; exact (advance_norm x).le)

theorem integrate_coeff (q : ℕ) (a : StripEndpoint) (n : ℤ) :
    endpoint (q+1) (integration a) n = endpoint q a n / symbol n := by
  have h := Complex.ofReal_ne_zero.mpr (stripBracket_pos' n).ne'
  change (stripBracket n ^ (q+1))⁻¹ • (phase n * a n) = _
  rw [endpoint,phase,Complex.real_smul,Complex.real_smul]
  push_cast
  rw [pow_succ]
  field_simp

theorem recover {q : ℕ} (a da : StripEndpoint) {z : ℤ → ℂ}
    (hz : endpoint q a = z) (hd : ∀ n, endpoint q da n = Complex.I * n * z n) :
    endpoint (q+1) (integration (a + da)) = z := by
  funext n
  simp only [integrate_coeff,endpoint_add,hz,hd]
  rw [div_eq_iff (symbol_ne _)]
  unfold symbol
  ring

end Rotating.EndTrace
#print axioms Rotating.EndTrace.recover