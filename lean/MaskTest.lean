import MaskRegion
import TurnEnergy

noncomputable section
namespace Rotating.Energy
open Set MeasureTheory Metric Filter Topology Weak Shell Pull FPW.ModeBanach
open scoped RealInnerProductSpace
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096

namespace Mask
variable (m : Mask) {Ω V : Set Plane}

def interiorBundle (l : Bundle) := ∀ i, ∀ᵐ x, x ∈ tsupport m.a → l i x = 0
def interiorDeformation (D : MatrixField) := ∀ i j, ∀ᵐ x, x ∈ tsupport m.a → D i j x = 0

theorem inside_test (h : V ∩ tsupport m.a ⊆ Ω) (v : H V) (i : Option (Fin 2)) :
    ∀ᵐ x, x ∉ tsupport m.a → (m.cut h v).val i x = 0 := by
  cases i with
  | none =>
    change ∀ᵐ x, x ∉ tsupport m.a → restrictValue Ω (m.cut h v) x = 0
    rw [cut_val]
    filter_upwards [m.mul_val (restrictValue V v)] with x he hx
    rw [he,image_eq_zero_of_notMem_tsupport hx,zero_smul]
  | some i =>
    change ∀ᵐ x, x ∉ tsupport m.a → derivative Ω i (m.cut h v) x = 0
    rw [cut_grad]
    filter_upwards [Lp.coeFn_add (multiply m.A (derivative V i v))
      (multiply (m.D i) (restrictValue V v)),m.mul_val (derivative V i v),
      m.mul_slope i (restrictValue V v)] with x h1 h2 h3 hx
    have he : m.a =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport m.a).isOpen_compl.mem_nhds hx] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hd : partialR i m.a x = 0 := by rw [partialR,he.fderiv_eq,fderiv_const_apply]; rfl
    rw [h1,Pi.add_apply,h2,h3,hd,he.eq_of_nhds,zero_smul,zero_smul,add_zero]

theorem inside_incident {W : Type} [TopologicalSpace W] [CompactSpace W]
    {proj : C(Plane,W)} {cut l : Bundle} {a y : C(W,ℝ)} {μ t : ℝ} {D : MatrixField}
    (hc : m.interiorBundle cut) (hl : Incident.consistent proj cut μ t D a y l) :
    m.interiorBundle l := by
  rintro (_|i)
  · filter_upwards [hc none,hl.2.1] with x hx he h
    rw [he,hx h,mul_zero]
  · filter_upwards [hc none,hc (some i),hl.2.2 i] with x hx hy he h
    rw [he,hx h,hy h]
    simp [Incident.incidentSlope]

theorem plain_test (h : V ∩ tsupport m.a ⊆ Ω) (v : H V) (D : MatrixField)
    (hi : m.interiorDeformation D) (γ : ℝ) (y β : Coef) (u : Bundle) :
    (∑ i, ∑ j, ∫ x, ⟪metricAt D i j x • u (some j) x,(m.cut h v).val (some i) x⟫) +
      (∫ x, ⟪massAt D γ 0 y β x • u none x,(m.cut h v).val none x⟫) =
    (∑ i : Fin 2, ⟪u (some i),(m.cut h v).val (some i)⟫) -
       ⟪u none,(m.cut h v).val none⟫ := by
  have hp (i j : Fin 2) :
      (∫ x, ⟪metricAt D i j x • u (some j) x,(m.cut h v).val (some i) x⟫) =
      if i = j then ⟪u (some i),(m.cut h v).val (some i)⟫ else 0 := by
    have he : (∫ x, ⟪metricAt D i j x • u (some j) x,(m.cut h v).val (some i) x⟫) =
        ∫ x, ⟪(if i = j then (1:ℝ) else 0) • u (some j) x,(m.cut h v).val (some i) x⟫ := by
      apply integral_congr_ae
      filter_upwards [hi 0 0,hi 0 1,hi 1 0,hi 1 1,m.inside_test h v (some i)] with x ha hb hc hd ht
      by_cases hx : x ∈ tsupport m.a
      · simp only [metricAt,ha hx,hb hx,hc hx,hd hx,add_zero,Pull.principal_one]
      rw [ht hx,inner_zero_right,inner_zero_right]
    rw [he]
    by_cases e : i = j
    · subst j
      simp only [if_true,one_smul,L2.inner_def]
    simp [e]
  simp_rw [hp]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true,sub_eq_add_neg]
  congr 1
  rw [L2.inner_def,← integral_neg]
  apply integral_congr_ae
  filter_upwards [hi 0 0,hi 0 1,hi 1 0,hi 1 1,m.inside_test h v none] with x ha hb hc hd ht
  by_cases hx : x ∈ tsupport m.a
  · simp [massAt,detAt,jac,ha hx,hb hx,hc hx,hd hx]
  simp [ht hx]

theorem lifting_zero (h : V ∩ tsupport m.a ⊆ Ω) (v : H V)
    {u : Bundle} (hu : m.interiorBundle u) (i : Option (Fin 2)) :
    ⟪u i,(m.cut h v).val i⟫ = 0 := by
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [hu i,m.inside_test h v i] with x h1 h2
  by_cases h3 : x ∈ tsupport m.a
  · rw [h1 h3,inner_zero_left,Pi.zero_apply]
  rw [h2 h3,inner_zero_right,Pi.zero_apply]

end Mask
end Rotating.Energy
#print axioms Rotating.Energy.Mask.plain_test
