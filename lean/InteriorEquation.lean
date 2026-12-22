import InteriorFactor
noncomputable section
namespace Rotating.Energy.Interior
open Set Filter Topology MeasureTheory TemperedDistribution FourierTransform Mask Meridian
open scoped SchwartzMap Real Laplacian LineDeriv ComplexConjugate RealInnerProductSpace
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096
variable {V : Set Plane} {u q : Square} {g : Smooth}

theorem equation (ho : IsOpen V)
    (Q : Wave 2) (hQ : ContDiffOn ℝ (↑(⊤:ℕ∞)) Q V)
    (he : ⇑q =ᵐ[volume.restrict V] fun x => Q x * u x)
    (h : ∀ φ : Smooth, tsupport ⇑φ ⊆ V →
      ⟪value (Ptest φ),u⟫ + ⟪q,value φ⟫ = ⟪value g,value φ⟫) :
    LocalEquation V (bar u) := by
  intro a ha
  obtain ⟨b,hb,eq⟩ := localized_potential ho ha u q Q hQ he
  obtain ⟨c,hc⟩ := localized_source ho ha g
  have hd : Inside V (b-a) := by
    have hs : tsupport ⇑(b-a) ⊆ tsupport ⇑b ∪ tsupport ⇑a := tsupport_sub _ _
    exact ⟨IsCompact.of_isClosed_subset (hb.1.union ha.1) (isClosed_tsupport _) hs,
      hs.trans (union_subset hb.2 ha.2)⟩
  have hn : ((-c : Smooth) : DistField) = -(c : DistField) :=
    map_neg (SchwartzMap.toTemperedDistributionCLM Plane ℂ volume) c
  have hd' : localize (b-a) (bar u) = localize b (bar u) - localize a (bar u) := by
    ext φ
    have ht : times (b-a) φ = times b φ - times a φ := by
      ext x
      simp [times_apply,sub_mul]
    change (bar u : DistField) (times (b-a) φ) = (bar u : DistField) (times b φ) -
      (bar u : DistField) (times a φ)
    rw [ht,map_sub]
  refine ⟨b-a,hd,-c,?_⟩
  rw [hn,hd',← eq,← hc,← sub_eq_add_neg]
  ext φ
  apply weak_complex h (times a φ)
  apply Subset.trans _ ha.2
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hn'
  apply hx
  rw [times_apply,image_eq_zero_of_notMem_tsupport hn',zero_mul]

theorem meridian_regular (ho : IsOpen V) {R : ℝ} (n : ℕ) (pos : ∀ x ∈ V, 0 < R+x 1)
    (he : ⇑q =ᵐ[volume.restrict V] force n R u)
    (h : ∀ φ : Smooth, tsupport ⇑φ ⊆ V →
      ⟪value (Ptest φ),u⟫ + ⟪q,value φ⟫ = ⟪value g,value φ⟫) :
    ∃ w : Wave 2, ContDiffOn ℝ (↑(⊤:ℕ∞)) w V ∧ ⇑u =ᵐ[volume.restrict V] w := by
  let Q := fun x : Plane => (((n:ℂ)-2)*(n-4)/4)/((R+x 1:ℝ):ℂ)^2
  have hc : ContDiffOn ℝ (↑(⊤:ℕ∞)) Q V := by
    have hy : ContDiffOn ℝ (↑(⊤:ℕ∞)) (fun x : Plane => R+x 1) V := by fun_prop
    have hd : ContDiffOn ℝ (↑(⊤:ℕ∞)) (fun x : Plane => ((R+x 1:ℝ):ℂ)^2) V :=
      (Complex.ofRealCLM.contDiff.comp_contDiffOn hy).pow 2
    have hi := hd.inv (fun x hx => pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (pos x hx).ne'))
    simp only [Q,div_eq_mul_inv]
    exact contDiffOn_const.mul hi
  obtain ⟨w,hw,hw'⟩ := representative ho (equation ho Q hc he h)
  refine ⟨Complex.conjCLE.toContinuousLinearMap ∘ w,
    Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn hw,?_⟩
  filter_upwards [hw',ae_restrict_of_ae (bar_ae u)] with x hx hx'
  change u x = conj (w x)
  rw [← hx,hx',starRingEnd_self_apply]

end Rotating.Energy.Interior
#print axioms Rotating.Energy.Interior.meridian_regular
