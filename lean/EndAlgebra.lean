import EndProduct

noncomputable section
namespace Rotating.EndTrace
open FPW FPW.StripPacked

theorem ext_at (q : ℕ) {a b : StripEndpoint} (h : endpoint q a = endpoint q b) : a = b := by
  apply lp.ext
  funext n
  have he := congrFun h n
  exact smul_right_injective ℂ (inv_ne_zero (pow_pos (stripBracket_pos' n) q).ne') he

def times (q : ℕ) (a b : StripEndpoint) : StripEndpoint :=
  packEnd q ((product_bound q).choose_spec.2 a b).2.1

theorem times_decode (q : ℕ) (a b : StripEndpoint) :
    endpoint q (times q a b) = coeff q a b := endpoint_packEnd _ _

theorem times_norm (q : ℕ) (a b : StripEndpoint) :
    ‖times q a b‖ ≤ (product_bound q).choose * ‖a‖ * ‖b‖ := by
  rw [← endpoint_norm q, times_decode]
  exact ((product_bound q).choose_spec.2 a b).2.2

theorem sum_coeff (q : ℕ) (a b : StripEndpoint) (n : ℤ) :
    Summable (fun k => tangent q a k * endpoint q b (n-k)) :=
  ((product_bound q).choose_spec.2 a b).1 n

def multiply (q : ℕ) : StripEndpoint →L[ℂ] StripEndpoint →L[ℂ] StripEndpoint := by
  refine (LinearMap.mk₂ ℂ (times q) ?_ ?_ ?_ ?_).mkContinuous₂ _ (times_norm q)
  · intro a b c
    apply ext_at q
    rw [endpoint_add,times_decode,times_decode,times_decode]
    funext n
    simp only [coeff,tangent,endpoint_add,add_mul]
    exact (sum_coeff q a c n).tsum_add (sum_coeff q b c n)
  · intro c a b
    apply ext_at q
    rw [endpoint_smul,times_decode,times_decode]
    funext n
    simp only [coeff,tangent,endpoint_smul,mul_assoc,tsum_mul_left]
  · intro a b c
    apply ext_at q
    rw [endpoint_add,times_decode,times_decode,times_decode]
    funext n
    simp only [coeff,endpoint_add,mul_add]
    exact (sum_coeff q a b n).tsum_add (sum_coeff q a c n)
  · intro c a b
    apply ext_at q
    rw [endpoint_smul,times_decode,times_decode]
    funext n
    simp only [coeff,endpoint_smul]
    rw [← tsum_mul_left]
    exact tsum_congr fun k => mul_left_comm _ _ _

end Rotating.EndTrace
#print axioms Rotating.EndTrace.multiply