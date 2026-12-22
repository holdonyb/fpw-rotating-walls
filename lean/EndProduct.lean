import Rotating.Critical

noncomputable section
namespace Rotating.EndTrace
open FPW FPW.StripPacked

/- The private scalar estimates below are reproduced from FPW.StripKernel
to cover the initial H¹ times L² step without imposing H¹ on both factors. -/


private theorem strip_cauchy {u v w : ℤ → ℝ} (hu : ∀ n, 0 ≤ u n)
    (hv : ∀ n, 0 ≤ v n) (hw : ∀ n, 0 ≤ w n) (su : Summable u) (sv : Summable v)
    (hb : ∀ n, w n ^ 2 ≤ u n * v n) :
    Summable w ∧ (∑' n, w n) ^ 2 ≤ (∑' n, u n) * ∑' n, v n := by
  have hs : ∀ S : Finset ℤ, ∑ n ∈ S, w n ≤ Real.sqrt ((∑' n, u n) * ∑' n, v n) := by
    intro S
    apply Real.le_sqrt_of_sq_le
    refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S
      (fun i _ => hu i) (fun i _ => hv i) (fun i _ => hb i)).trans ?_
    exact mul_le_mul (su.sum_le_tsum S (fun i _ => hu i)) (sv.sum_le_tsum S (fun i _ => hv i))
      (Finset.sum_nonneg (fun i _ => hv i)) (tsum_nonneg hu)
  have hsum := summable_of_sum_le (f := w) hw hs
  refine ⟨hsum, ?_⟩
  exact (pow_le_pow_left₀ (tsum_nonneg hw) (hsum.tsum_le_of_sum_le hs) 2).trans_eq
    (Real.sq_sqrt (mul_nonneg (tsum_nonneg hu) (tsum_nonneg hv)))

private theorem strip_summable_inv_bracket :
    Summable (fun n => 1 / stripBracket n ^ 2) := by
  have h : Summable (fun n : ℤ => 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_int_pow.mpr (by norm_num)
  have hd : Summable (fun n : ℤ => if n = 0 then (1 : ℝ) else 0) :=
    (hasSum_ite_eq 0 (1 : ℝ)).summable
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ (h.add hd)
  intro n
  rw [stripBracket_sq]
  by_cases hn : n = 0
  · simp [hn]
  · have hne : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    simp only [hn, if_false, add_zero]
    exact one_div_le_one_div_of_le (by positivity) (le_add_of_nonneg_left zero_le_one)

private def stripEmbedConstant : ℝ := Real.sqrt (∑' n, 1 / stripBracket n ^ 2) + 1

private theorem strip_embed_positive : 0 < stripEmbedConstant := by
  unfold stripEmbedConstant
  positivity

private theorem strip_embed_bound {s : ℕ} (hs : 1 ≤ s) {a : ℤ → ℝ}
    (ha : ∀ n, 0 ≤ a n) (h : Summable (fun n => (stripBracket n ^ s * a n) ^ 2)) :
    Summable a ∧ (∑' n, a n) ^ 2 ≤
      stripEmbedConstant ^ 2 * ∑' n, (stripBracket n ^ s * a n) ^ 2 := by
  have hi : ∀ n, a n ^ 2 ≤ (1 / stripBracket n ^ 2) * (stripBracket n ^ s * a n) ^ 2 := by
    intro n
    have hp := stripBracket_one_le n
    have hpos : 0 < stripBracket n := lt_of_lt_of_le zero_lt_one hp
    have hpow : stripBracket n ≤ stripBracket n ^ s := by
      simpa using (pow_le_pow_right₀ hp hs)
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), mul_comm, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hpos.le (ha n))
      (mul_le_mul_of_nonneg_right hpow (ha n)) 2
  obtain ⟨hsum, hi'⟩ := strip_cauchy (fun _ => by positivity) (fun _ => sq_nonneg _)
    ha strip_summable_inv_bracket h hi
  have hp : (∑' n, 1 / stripBracket n ^ 2) ≤ stripEmbedConstant ^ 2 := by
    unfold stripEmbedConstant
    exact (Real.sqrt_le_iff.mp (le_add_of_nonneg_right zero_le_one)).2
  exact ⟨hsum, hi'.trans (mul_le_mul_of_nonneg_right hp (tsum_nonneg (fun _ => sq_nonneg _)))⟩


def order (q : ℕ) := max 1 q
def tangent (q : ℕ) (a : StripEndpoint) := endpoint (order q) a
def coeff (q : ℕ) (a b : StripEndpoint) (n : ℤ) :=
  ∑' k, tangent q a k * endpoint q b (n-k)

theorem tangent_bound (q : ℕ) (a : StripEndpoint) :
    Summable (fun k => ‖tangent q a k‖) ∧
    (∑' k, ‖tangent q a k‖)^2 ≤ stripEmbedConstant^2 * ‖a‖^2 := by
  obtain ⟨hs,hb⟩ := strip_embed_bound (le_max_left 1 q) (fun _ => norm_nonneg _)
    (endpoint_summable (order q) a)
  refine ⟨hs,?_⟩
  rw [← endpoint_norm (order q) a,Real.sq_sqrt (tsum_nonneg (fun _ => sq_nonneg _))]
  exact hb

theorem product_bound (q : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : StripEndpoint,
      (∀ n, Summable (fun k => tangent q a k * endpoint q b (n-k))) ∧
      Summable (fun n => (stripBracket n ^ q * ‖coeff q a b n‖)^2) ∧
      Real.sqrt (∑' n, (stripBracket n ^ q * ‖coeff q a b n‖)^2) ≤ C * ‖a‖ * ‖b‖ := by
  have h (a b : StripEndpoint) (n : ℤ) :
      Summable (fun k => ‖tangent q a k‖ * ‖endpoint q b (n-k)‖) := by
    have hb := endpoint_summable q b
    have hb' := (strip_l2_bound zero_le_one hb (v := fun k => ‖endpoint q b k‖)
      (fun k => ⟨norm_nonneg _,by rw [one_mul]; exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (stripBracket_one_le k))⟩)).1
    exact (strip_young_one_two (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      (tangent_bound q a).1 hb').1 n
  have hm (a b : StripEndpoint) (n : ℤ) :
      Summable (fun k => ‖tangent q a k * endpoint q b (n-k)‖) := by
    simpa only [norm_mul] using h a b n
  have hl (a b : StripEndpoint) (n : ℤ) :
      ‖coeff q a b n‖ ≤ ∑' k, ‖tangent q a k‖ * ‖endpoint q b (n-k)‖ := by
    simpa only [norm_mul,coeff] using norm_tsum_le_tsum_norm (hm a b n)
  by_cases hq : 1 ≤ q
  · obtain ⟨C,hC,hy⟩ := strip_weighted_young q hq
    refine ⟨C,hC,fun a b => ⟨fun n => (hm a b n).of_norm,?_⟩⟩
    have he : order q = q := max_eq_right hq
    have ht : tangent q a = endpoint q a := by rw [tangent,he]
    obtain ⟨hu,hv⟩ := hy (fun k => ‖tangent q a k‖) (fun k => ‖endpoint q b k‖)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (by rw [ht]; exact endpoint_summable _ _)
      (endpoint_summable _ _)
    rw [ht,endpoint_norm,endpoint_norm] at hv
    have hf := strip_l2_bound zero_le_one hu (v := fun n => stripBracket n ^ q * ‖coeff q a b n‖)
      (fun n => ⟨mul_nonneg (pow_nonneg (stripBracket_nonneg _) _) (norm_nonneg _),
        by rw [one_mul]; exact mul_le_mul_of_nonneg_left (hl a b n) (pow_nonneg (stripBracket_nonneg _) _)⟩)
    rw [ht,one_mul] at hf
    exact ⟨hf.1,hf.2.trans hv⟩
  · have he : q = 0 := by omega
    subst q
    refine ⟨stripEmbedConstant,strip_embed_positive,fun a b => ⟨fun n => (hm a b n).of_norm,?_⟩⟩
    have hb := endpoint_summable 0 b
    have hb' := endpoint_norm 0 b
    simp only [pow_zero,one_mul] at hb hb' ⊢
    obtain ⟨_,hu,hv⟩ := strip_young_one_two (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      (tangent_bound 0 a).1 hb
    have hf := strip_l2_bound zero_le_one hu (v := fun n => ‖coeff 0 a b n‖)
      (fun n => ⟨norm_nonneg _,by rw [one_mul]; exact hl a b n⟩)
    rw [one_mul] at hf
    refine ⟨hf.1,hf.2.trans ?_⟩
    rw [← hb', Real.sqrt_le_iff]
    have := strip_embed_positive
    refine ⟨by positivity,?_⟩
    rw [mul_pow,mul_pow,Real.sq_sqrt (tsum_nonneg (fun _ => sq_nonneg _))]
    exact hv.trans (mul_le_mul_of_nonneg_right (tangent_bound 0 a).2
      (tsum_nonneg (fun _ => sq_nonneg _)))

end Rotating.EndTrace
#print axioms Rotating.EndTrace.product_bound