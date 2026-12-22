import EnergyForm
noncomputable section
namespace Rotating.Energy
open MeasureTheory Pull Filter Topology
open scoped ENNReal RealInnerProductSpace
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000

/-- Identification is on all L² inputs, with equality of representatives
almost everywhere for each input. -/
def Acts (T : Op) (a : Plane → ℝ) := ∀ f : Square,
  ⇑(T f) =ᵐ[volume] fun x => a x • f x

variable {A B : Op} {a b : Plane → ℝ}

theorem scalar_action (a : Coef) : Acts (multiply a) a := multiply_ae a

theorem identity_action : Acts 1 (fun _ => 1) := by
  intro f
  change ⇑f =ᵐ[volume] _
  simp

theorem Acts.add (ha : Acts A a) (hb : Acts B b) : Acts (A+B) (fun x => a x+b x) := by
  intro f
  change ⇑(A f + B f) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_add (A f) (B f),ha f,hb f] with x h h1 h2
  rw [h,Pi.add_apply,h1,h2,add_smul]

theorem Acts.sub (ha : Acts A a) (hb : Acts B b) : Acts (A-B) (fun x => a x-b x) := by
  intro f
  change ⇑(A f - B f) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_sub (A f) (B f),ha f,hb f] with x h h1 h2
  rw [h,Pi.sub_apply,h1,h2,sub_smul]

theorem Acts.neg (ha : Acts A a) : Acts (-A) (fun x => -a x) := by
  intro f
  change ⇑(-A f) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_neg (A f),ha f] with x h h1
  rw [h,Pi.neg_apply,h1,neg_smul]

theorem Acts.mul (ha : Acts A a) (hb : Acts B b) : Acts (A*B) (fun x => a x*b x) := by
  intro f
  change ⇑(A (B f)) =ᵐ[volume] _
  filter_upwards [ha (B f),hb f] with x h1 h2
  rw [h1,h2,mul_smul]

theorem Acts.scale (c : ℝ) (ha : Acts A a) : Acts (c • A) (fun x => c*a x) := by
  intro f
  change ⇑(c • A f) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_smul c (A f),ha f] with x h h1
  rw [h,Pi.smul_apply,h1,mul_smul]

theorem Acts.inverse (ha : Acts A a) (hA : IsUnit A) (nz : ∀ᵐ x, a x ≠ 0) :
    Acts (Ring.inverse A) (fun x => (a x)⁻¹) := by
  intro f
  have he : A (Ring.inverse A f) = f := DFunLike.congr_fun (Ring.mul_inverse_cancel _ hA) f
  have hh := ha (Ring.inverse A f)
  rw [he] at hh
  filter_upwards [hh,nz] with x h hx
  rw [h,inv_smul_smul₀ hx]

theorem Acts.pair (ha : Acts A a) (f g : Square) :
    ⟪A f,g⟫ = ∫ x, ⟪a x • f x,g x⟫ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ha f] with x h
  rw [h]

end Rotating.Energy
#print axioms Rotating.Energy.Acts.inverse
#print axioms Rotating.Energy.Acts.pair
