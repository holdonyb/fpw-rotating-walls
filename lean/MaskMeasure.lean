import MaskSource
noncomputable section
namespace Rotating.Energy.Mask
open MeasureTheory Set Metric Weak Shell Filter Topology
open scoped RealInnerProductSpace ComplexConjugate
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096
variable (m : Mask) {Ω V K : Set Plane}

theorem continuous_lap : Continuous (lap m.wave) := by
  change Continuous (fun x => ∑ i, partialD i (partialD i m.wave) x)
  apply continuous_finsetSum
  intro i _
  exact ((partial_one m.wave_smooth i).continuous_fderiv_apply (by simp)).comp
      (continuous_id.prodMk continuous_const)

def coef (K : Set Plane) : Coeff K where
  lap := ⟨fun x => lap m.wave x.val,m.continuous_lap.comp continuous_subtype_val⟩
  x := ⟨fun x => 2 * partialD 0 m.wave x.val,continuous_const.mul
    ((partial_one m.wave_smooth 0).continuous.comp continuous_subtype_val)⟩
  y := ⟨fun x => 2 * partialD 1 m.wave x.val,continuous_const.mul
    ((partial_one m.wave_smooth 1).continuous.comp continuous_subtype_val)⟩

def adj (K : Set Plane) : Coeff K where
  lap := ⟨fun x => -conj ((m.coef K).lap x),by fun_prop⟩
  x := ⟨fun x => -conj ((m.coef K).x x),by fun_prop⟩
  y := ⟨fun x => -conj ((m.coef K).y x),by fun_prop⟩

theorem smooth_data (hk : IsCompact K) (f : Smooth) (hf : tsupport f ⊆ Ω) :
    ∀ᵐ z : K ∂area K, (data Ω hk).val (ofSmooth f hf) z = f z.val ∧
      (data Ω hk).dx (ofSmooth f hf) z = partialD 0 f z.val ∧
      (data Ω hk).dy (ofSmooth f hf) z = partialD 1 f z.val := by
  have aux (g : Smooth) : ∀ᵐ z : K ∂area K, read hk (value g) z = g z.val := by
    filter_upwards [take1_eq hk (value g),lift_ae hk (value_ae g)] with z h1 h2
    exact h1.trans h2
  have hx := aux (diff 0 f)
  have hy := aux (diff 1 f)
  simp only [diff_apply] at hx hy
  exact (aux f).and (hx.and hy)

variable [CompactSpace K]

theorem measured (hk : IsCompact K) (f : Smooth) (hf : tsupport f ⊆ Ω) :
    ⇑(comm (m.coef K) (data Ω hk) (ofSmooth f hf)) =ᵐ[area K] fun x => m.source f x.val := by
  filter_upwards [comm_ae (m.coef K) (data Ω hk) (ofSmooth f hf),smooth_data hk f hf]
    with x h1 h2
  rw [h1,h2.1,h2.2.1,h2.2.2,source_eq,cutSource,Fin.sum_univ_two,← add_assoc]
  rfl

theorem returned (hk : IsCompact K) (ha : m.Away K)
    (f : Smooth) (hf : tsupport f ⊆ Ω) (x : Plane) :
    (∫ y : K, green 2 ‖x-y.val‖ * comm (m.coef K) (data Ω hk) (ofSmooth f hf) y ∂area K) =
      freeField (m.source f) x := by
  rw [field_eq]
  let p := fun y : Plane => m.source f y * green 2 ‖x-y‖
  have he : (∫ y : K, p y.val ∂area K) = ∫ y, p y := by
    rw [area,integral_subtype_comap hk.measurableSet]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    unfold p
    rw [image_eq_zero_of_notMem_tsupport (mt (@m.support_source K hk.isClosed ha f y) hy),zero_mul]
  refine Eq.trans ?_ he
  apply integral_congr_ae
  filter_upwards [m.measured hk f hf] with y hy
  rw [hy,mul_comm]

theorem adj_test (hk : IsCompact K) (g : Smooth) (hg : tsupport g ⊆ V) :
    ∀ᵐ z : K ∂area K, comm (m.adj K) (tests V hk) (ofSmooth g hg) z = -conj (m.source g z.val) := by
  have hd (i : Fin 2) : ∀ᵐ z : K ∂area K,
      derivative V i (ofSmooth g hg) z.val = partialD i g z.val := by
    have he := lift_ae hk (value_ae (diff i g))
    simp only [diff_apply] at he
    exact he
  filter_upwards [comm_ae (m.adj K) (tests V hk) (ofSmooth g hg),test_ae V hk (ofSmooth g hg),
    lift_ae hk (value_ae g),hd 0,hd 1] with z h ht h0 h1 h2
  change restrictValue V (ofSmooth g hg) z.val = _ at h0
  rw [h,ht.1,ht.2.1,ht.2.2,h0,h1,h2,source_eq,cutSource,Fin.sum_univ_two]
  simp only [adj,coef,ContinuousMap.coe_mk,map_neg,map_add,map_mul]
  ring

theorem adjoint_load (hk : IsCompact K) (ha : m.Away K) (hs : tsupport m.a ⊆ V)
    (g : Smooth) (w : C(K,ℂ)) (hw : ∀ x : K, w x = g x.val) (v : H V) :
    m.bracket univ V (ofSmooth g (subset_univ _)) v = weakSource (m.adj K) (tests V hk) w v := by
  let L := m.bracket univ V (ofSmooth g (subset_univ _))
  let R := weakSource (m.adj K) (tests V hk) w
  refine graph_induction (p := fun a => L a = R a) (isClosed_eq L.continuous R.continuous) ?_ v
  intro f hf
  change m.bracket univ V (ofSmooth g (subset_univ _)) (ofSmooth f hf) =
    (∫ x : K, w x * comm (m.adj K) (tests V hk) (ofSmooth f hf) x ∂area K).re
  rw [swap,smooth_bracket m (subset_univ _) (inter_subset_right.trans hs)]
  change -⟪value (m.source f),value g⟫ = _
  rw [square_pair]
  have hi := product_integrable (comm (m.adj K) (tests V hk) (ofSmooth f hf)) w
  refine Eq.trans ?_ (integral_re hi)
  rw [← integral_neg]
  let p := fun x : Plane => -⟪m.source f x,g x⟫
  have he : (∫ x : K, p x.val ∂area K) = ∫ x, p x := by
    rw [area,integral_subtype_comap hk.measurableSet]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    unfold p
    rw [image_eq_zero_of_notMem_tsupport (mt (@m.support_source K hk.isClosed ha f x) hx),
      inner_zero_left,neg_zero]
  refine he.symm.trans (integral_congr_ae ?_)
  filter_upwards [m.adj_test hk f hf] with x hx
  unfold p
  rw [hx,hw,real_inner_eq_re_inner ℂ,mul_neg,map_neg]
  rfl

end Rotating.Energy.Mask
#print axioms Rotating.Energy.Mask.adjoint_load
#print axioms Rotating.Energy.Mask.returned
