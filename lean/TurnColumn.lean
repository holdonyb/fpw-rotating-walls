import LocalPair
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

noncomputable section
namespace Rotating.Circle
open Set FPW FPW.StripPacked
open scoped Real ComplexConjugate
variable {L : ℝ} {s K : ℕ} {hL : 0 < L} {hs : 1 ≤ s}

theorem weight_add (j : ℤ) (t u : ℝ) :
    weight j (t+u) = weight j t * weight j u := by
  unfold weight oscExp
  rw [← Complex.exp_add,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_mul,
    Complex.ofReal_mul]
  ring_nf

theorem shifted_mean (j : ℤ) (t : ℝ) {f : ℝ → ℂ} (h : Function.Periodic f (2*π)) :
    mean j (fun u => f (u-t)) = weight j t * mean j f := by
  let a := fun u => weight j u * f u
  have ha : Function.Periodic a (2*π) := by
    intro u
    simp only [a,weight_add,weight_endpoints,h u]
    simp [weight,oscExp]
  have e (u : ℝ) : weight j u * f (u-t) = weight j t * a (u-t) := by
    unfold a
    rw [← mul_assoc,← weight_add,add_sub_cancel]
  unfold mean
  simp only [e]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_sub_right a,
    show 2 * π - t = 0 - t + 2 * π by ring,ha.intervalIntegral_add_eq _ 0,zero_add,
    mul_div_assoc]

structure Chart (hL : 0 < L) (hs : 1 ≤ s) (K : ℕ) where
  U : Function2
  Ux : Function2
  Uxx : Function2
  Ut : Function2
  Utt : Function2
  V : Function2
  C : StripPacked (2*L)
  low : StripPacked (2*L)
  Z : StripEndpoint
  cylinder : Cylinder L V U Ux Uxx Ut Utt
  valid : Admissible (by linarith only [hL] : 0 < 2*L) hs K C
  potential : ∀ x ∈ Icc 0 (2*L), Continuous (V x) ∧ Function.Periodic (V x) (2*π) ∧
      ∀ t, conj (V x t) = V x t
  coeff : ∀ x ∈ Icc 0 (2*L), ∀ j, raw s C j x = mean j (V x)
  measured : ∀ j, EqOn (raw (s+1) low j) (stripLower K (mode U) j) (Icc 0 (2*L))
  terminal : endpoint (s+1) Z = fun j => mode U j (2*L)
  zero : ∀ t, U 0 t = 0

def Chart.column (p : Chart hL hs K) : Column hL hs K :=
  p.cylinder.column (potential_expansion
    (fun x hx => ⟨(p.potential x (Ioo_subset_Icc_self hx)).1,
      (p.potential x (Ioo_subset_Icc_self hx)).2.1⟩)
    (fun x hx => p.coeff x (Ioo_subset_Icc_self hx)) hL hs)
    p.valid (fun j x hx => by
      rw [p.coeff x hx,p.coeff x hx,real_mean (p.potential x hx).2.2])
    p.measured p.terminal p.zero

theorem Chart.trace (p : Chart hL hs K) (θ : ℝ) :
    WallProjection.middleValue L (s+1) p.column.packed θ = p.U L θ := by
  have hi : L ∈ Icc 0 (2*L) := ⟨hL.le,by linarith⟩
  exact middle_field p.column (continuous_slice p.cylinder.cont hi)
    (p.cylinder.period _ hi) (fun _ => rfl) θ

theorem Chart.shift {p q : Chart hL hs K} {t : ℝ}
    (he : ∀ θ, q.U L θ = p.U L (θ-t)) (j : ℤ) :
    q.column.u j L = weight j t * p.column.u j L := by
  change mean j (q.U L) = weight j t * mean j (p.U L)
  rw [funext he]
  exact shifted_mean j t (p.cylinder.period _ ⟨hL.le,by linarith⟩)

end Rotating.Circle
#print axioms Rotating.Circle.Chart.shift
#print axioms Rotating.Circle.Chart.trace
