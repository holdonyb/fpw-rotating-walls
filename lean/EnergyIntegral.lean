import EnergyPull
import EnergyAction

noncomputable section
namespace Rotating.Energy
open MeasureTheory Pull Filter Topology Weak
open scoped RealInnerProductSpace
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

variable {A B C D : Op} {a b c d : Plane → ℝ}

theorem jac_acts (ha : Acts A a) (hb : Acts B b) (hc : Acts C c) (hd : Acts D d) :
    Acts (jac A B C D) (fun x => jac (a x) (b x) (c x) (d x)) :=
  (ha.mul hd).sub (hb.mul hc)

theorem row_acts (ha : Acts A a) (hb : Acts B b) (hc : Acts C c) (hd : Acts D d)
    (i : Fin 2) :
    Acts (row A B C D i).1 (fun x => (row (a x) (b x) (c x) (d x) i).1) ∧
    Acts (row A B C D i).2 (fun x => (row (a x) (b x) (c x) (d x) i).2) := by
  by_cases h : i = 0
  · simp only [row,if_pos h]
    exact ⟨hd,hb.neg⟩
  · simp only [row,if_neg h]
    exact ⟨hc.neg,ha⟩

theorem principal_acts (ha : Acts A a) (hb : Acts B b) (hc : Acts C c) (hd : Acts D d)
    (hu : IsUnit (jac A B C D)) (h : ∀ᵐ x, jac (a x) (b x) (c x) (d x) ≠ 0)
    (i j : Fin 2) :
    Acts (Pull.principal A B C D i j) (fun x => Pull.principal (a x) (b x) (c x) (d x) i j) := by
  obtain ⟨hi,hk⟩ := row_acts ha hb hc hd i
  obtain ⟨hj,hl⟩ := row_acts ha hb hc hd j
  simp only [Pull.principal,Ring.inverse_eq_inv]
  exact ((jac_acts ha hb hc hd).inverse hu h).mul ((hi.mul hj).add (hk.mul hl))

theorem potential_acts (ha : Acts A a) (hb : Acts B b) (γ t : ℝ)
    (hu : IsUnit (1 + t • A)) (h : ∀ᵐ x, 1+t*a x ≠ 0) :
    Acts (potential t A B γ) (fun x => γ*t*t*(b x*(1+t*a x)⁻¹*(1+t*a x)⁻¹)-1) := by
  have hw := (identity_action.add (ha.scale t)).inverse hu h
  exact (((hb.mul hw).mul hw).scale (γ*t*t)).sub identity_action

theorem integral_form {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (ι : V →L[ℝ] Bundle) (M : Fin 2 → Fin 2 → Op) (q : Op)
    (m : Fin 2 → Fin 2 → Plane → ℝ) (w : Plane → ℝ)
    (hM : ∀ i j, Acts (M i j) (m i j)) (hq : Acts q w) (u : Bundle) (v : V) :
    form ι M q u v =
      (∑ i, ∑ j, ∫ x, ⟪m i j x • u (some j) x,ι v (some i) x⟫) +
      ∫ x, ⟪w x • u none x,ι v none x⟫ := by
  rw [form_apply,hq.pair]
  refine congrArg (· + _) (Finset.sum_congr rfl ?_)
  intro i _
  exact Finset.sum_congr rfl (fun j _ => (hM i j).pair _ _)

end Rotating.Energy
#print axioms Rotating.Energy.principal_acts
#print axioms Rotating.Energy.potential_acts
#print axioms Rotating.Energy.integral_form
