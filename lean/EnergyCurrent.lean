import MaskMeasure

noncomputable section
namespace Rotating.Energy
open Set MeasureTheory Filter Topology SchwartzMap Weak
open scoped RealInnerProductSpace ComplexConjugate
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096

variable {Ω V K : Set Plane}

theorem include_in (u : H Ω) (h : Ω ⊆ V) : u.val ∈ space V := by
  have hs : denseGraph Ω ≤ denseGraph V := by
    rintro _ ⟨f,hf,rfl⟩
    exact ⟨f,hf.trans h,rfl⟩
  exact closure_mono (show (denseGraph Ω : Set Bundle) ⊆ (denseGraph V : Set Bundle) from hs)
    (show u.val ∈ closure (denseGraph Ω : Set Bundle) from u.property)

def full (u : H Ω) : H univ := ⟨u.val,include_in u (subset_univ _)⟩

theorem graph_I (f : Smooth) : graph (Complex.I • f) = Complex.I • graph f := by
  have he (g : Smooth) : value (Complex.I • g) = Complex.I • value g := by
    apply Lp.ext
    filter_upwards [Mask.value_ae (Complex.I • g),Mask.value_ae g,
      Lp.coeFn_smul Complex.I (value g)] with x h1 h2 h3
    rw [h1,h3,Pi.smul_apply,h2,smul_apply]
  apply PiLp.ext
  rintro (_|i)
  · exact he f
  change value (diff i (Complex.I • f)) = Complex.I • value (diff i f)
  rw [diff,LineDeriv.lineDerivOp_smul,he]
  rfl

theorem im_mem (u : H Ω) : Complex.I • u.val ∈ space Ω := by
  refine graph_induction (p := fun a : H Ω => Complex.I • a.val ∈ space Ω)
    ((denseGraph Ω).isClosed_topologicalClosure.preimage
      (continuous_const.smul continuous_subtype_val)) ?_ u
  intro f hf
  change Complex.I • graph f ∈ space Ω
  rw [← graph_I]
  exact (ofSmooth (Complex.I • f)
    ((tsupport_smul_subset_right (fun _ => Complex.I) f).trans hf)).property

def im (u : H Ω) : H Ω := ⟨Complex.I • u.val,im_mem u⟩

theorem im_ae (u : H Ω) : ⇑(restrictValue Ω (im u)) =ᵐ[volume]
    fun x => Complex.I * restrictValue Ω u x := Lp.coeFn_smul Complex.I (restrictValue Ω u)

theorem skew_I (x y : Square) : ⟪Complex.I • x,y⟫ = -⟪x,Complex.I • y⟫ := by
  rw [L2.inner_def,L2.inner_def,← integral_neg]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul Complex.I x,Lp.coeFn_smul Complex.I y] with a hx hy
  rw [hx,hy,Pi.smul_apply,Pi.smul_apply,real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ,inner_smul_left,
    inner_smul_right,Complex.conj_I,neg_mul,map_neg]

theorem helm_I (u v : H Ω) : helm Ω (im u) v = -helm Ω u (im v) := by
  rw [helm_apply,helm_apply]
  change (∑ i, ⟪Complex.I • derivative Ω i u,derivative Ω i v⟫) -
    ⟪Complex.I • restrictValue Ω u,restrictValue Ω v⟫ =
    -((∑ i, ⟪derivative Ω i u,Complex.I • derivative Ω i v⟫) -
    ⟪restrictValue Ω u,Complex.I • restrictValue Ω v⟫)
  simp_rw [skew_I,Finset.sum_neg_distrib,neg_sub_neg,neg_sub]

namespace Mask
variable (m : Mask)

theorem local_pair (hk : IsClosed K) (ha : m.Away K) (u : H Ω)
    (v : H V) (he : ⇑(restrictValue Ω u) =ᵐ[volume.restrict K] ⇑(restrictValue V v))
    {U : Set Plane} (w : H U) :
    m.bracket U Ω w u = m.bracket U V w v := by
  suffices ∀ t : H univ, m.bracket univ univ t (full u) =
      m.bracket univ univ t (full v) from this (full w)
  intro t
  let L := m.bracket univ univ
  refine graph_induction (p := fun z => L z (full u) = L z (full v))
    (isClosed_eq (L.flip (full u)).continuous (L.flip (full v)).continuous) ?_ t
  intro f hf
  unfold L
  rw [m.smooth_bracket (subset_univ _) (subset_univ _),
    m.smooth_bracket (subset_univ _) (subset_univ _),L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(ae_restrict_iff' hk.measurableSet).mp he,value_ae (m.source f)] with x h hx
  by_cases hz : x ∈ K
  · exact congrArg (fun a : ℂ => ⟪value (m.source f) x,a⟫) (h hz)
  rw [hx,image_eq_zero_of_notMem_tsupport (mt (@m.support_source K hk ha f x) hz),
    inner_zero_left,inner_zero_left]

theorem local_current (hk : IsClosed K) (ha : m.Away K) (u : H Ω)
    (v : H V) (he : ⇑(restrictValue Ω u) =ᵐ[volume.restrict K] ⇑(restrictValue V v)) :
    m.bracket Ω Ω u (im u) = m.bracket V V v (im v) := by
  have he' : ⇑(restrictValue Ω (im u)) =ᵐ[volume.restrict K] ⇑(restrictValue V (im v)) := by
    filter_upwards [ae_restrict_of_ae (im_ae u),ae_restrict_of_ae (im_ae v),he] with x hu hv h
    rw [hu,hv,h]
  rw [m.local_pair hk ha (im u) (im v) he',m.swap u (im v),m.local_pair hk ha u v he,
    ← m.swap v (im v)]

theorem current_zero (u : H Ω)
    (he : ∀ v, helm Ω u (m.cut (V := Ω) inter_subset_left v) = 0) :
    m.bracket Ω Ω u (im u) = 0 := by
  have hs (a b : H Ω) : helm Ω a b = helm Ω b a := by
    rw [helm_apply,helm_apply]
    simp_rw [real_inner_comm (restrictValue Ω b)]
    exact congrArg (· - _) (Finset.sum_congr rfl (fun _ _ => real_inner_comm _ _))
  have hh := m.weak_product (V := Ω) inter_subset_left inter_subset_left u (im u)
  have hcomm : im (m.cut (V := Ω) inter_subset_left u) =
      m.cut (V := Ω) inter_subset_left (im u) := by
    apply value_injective
    apply Lp.ext
    have heq := im_ae (m.cut (V := Ω) inter_subset_left u)
    rw [cut_val] at heq ⊢
    filter_upwards [heq,m.mul_val (restrictValue Ω u),m.mul_val (restrictValue Ω (im u)),
      im_ae u] with x h1 h2 h3 h4
    rw [h1,h2,h3,h4,mul_smul_comm]
  rw [hs _ (im u),helm_I,hcomm,he,neg_zero,zero_add] at hh
  exact hh.symm

end Mask
end Rotating.Energy
#print axioms Rotating.Energy.Mask.current_zero
#print axioms Rotating.Energy.Mask.local_current
