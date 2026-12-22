import EnergySpace
noncomputable section
namespace Rotating.Energy
open MeasureTheory Metric Filter Topology Set SchwartzMap Weak
open scoped RealInnerProductSpace

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 500000

def ip (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] : V →L[ℝ] Dual V :=
  innerSL ℝ (E := V)

variable (Ω : Set Plane)

def testValue : Square →L[ℝ] Dual (H Ω) :=
  ((ip Square).flip.comp (restrictValue Ω)).flip

def mass : H Ω →L[ℝ] Dual (H Ω) :=
  (testValue Ω).comp (restrictValue Ω)

def helm : H Ω →L[ℝ] Dual (H Ω) :=
  ip (H Ω) - (mass Ω + mass Ω)

theorem shifted (hΩ : Bornology.IsBounded Ω) :
    IsCompactOperator (mass Ω + mass Ω) ∧ IsCoercive (helm Ω + (mass Ω + mass Ω)) := by
  have hm : IsCompactOperator (mass Ω) := (rellich Ω hΩ).clm_comp (testValue Ω)
  refine ⟨hm.add hm,1,one_pos,?_⟩
  intro u
  change 1 * ‖u‖ * ‖u‖ ≤ ⟪u,u⟫ - (mass Ω u u + mass Ω u u) + (mass Ω u u + mass Ω u u)
  rw [sub_add_cancel,one_mul,← sq,real_inner_self_eq_norm_sq]

theorem helm_apply (u v : H Ω) :
    helm Ω u v = (∑ i, ⟪derivative Ω i u,derivative Ω i v⟫) -
      ⟪restrictValue Ω u,restrictValue Ω v⟫ := by
  change ⟪u.val,v.val⟫ - (⟪restrictValue Ω u,restrictValue Ω v⟫ +
    ⟪restrictValue Ω u,restrictValue Ω v⟫) = _
  rw [PiLp.inner_apply,Fintype.sum_option]
  change (⟪restrictValue Ω u,restrictValue Ω v⟫ +
    ∑ i, ⟪derivative Ω i u,derivative Ω i v⟫) - _ = _
  abel

theorem square_pair (f g : Smooth) : ⟪value f,value g⟫ = ∫ x, ⟪f x,g x⟫ := by
  change ⟪f.toLp 2,g.toLp 2⟫ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [f.coeFn_toLp 2 volume,g.coeFn_toLp 2 volume] with x hx hy
  rw [hx,hy]

theorem weak_derivative (u : H Ω) (i : Fin 2) (φ : Smooth) :
    ⟪value φ,derivative Ω i u⟫ = -⟪grad i φ,restrictValue Ω u⟫ := by
  let S := {v : Bundle | ⟪value φ,v (some i)⟫ = -⟪grad i φ,v none⟫}
  have hs : IsClosed S := isClosed_eq (by fun_prop) (by fun_prop)
  apply show u.val ∈ S from closure_minimal (t := S) ?_ hs
    (show u.val ∈ closure (denseGraph Ω : Set Bundle) from u.property)
  rintro _ ⟨f,_,rfl⟩
  change ⟪value φ,value (diff i f)⟫ = -⟪value (diff i φ),value f⟫
  rw [square_pair,square_pair]
  exact integral_bilinear_lineDerivOp_right_eq_neg_left φ f (innerSL ℝ)
    (EuclideanSpace.single i (1:ℝ))

theorem value_injective : Function.Injective (restrictValue Ω) := by
  suffices ∀ w, restrictValue Ω w = 0 → w = 0 by
    intro u v he
    exact sub_eq_zero.mp (this (u-v) (by rw [map_sub,he,sub_self]))
  intro w hw
  apply Subtype.ext
  apply PiLp.ext
  rintro (_|i)
  · exact hw
  have hd : DenseRange value := denseRange_toLpCLM ENNReal.ofNat_ne_top
  have hall : ∀ g : Square, ⟪g,derivative Ω i w⟫ = 0 := by
    intro g
    refine hd.induction_on g (p := fun z => ⟪z,derivative Ω i w⟫ = 0)
      (isClosed_eq (by fun_prop) continuous_const) ?_
    intro f
    rw [weak_derivative,hw,inner_zero_right,neg_zero]
  exact inner_self_eq_zero.mp (hall _)

end Rotating.Energy
#print axioms Rotating.Energy.shifted
#print axioms Rotating.Energy.helm_apply
#print axioms Rotating.Energy.value_injective
