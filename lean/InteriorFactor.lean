import InteriorWeak
noncomputable section
namespace Rotating.Energy.Interior
open Set Filter Topology MeasureTheory TemperedDistribution FourierTransform Mask Meridian
open scoped SchwartzMap Real Laplacian LineDeriv ComplexConjugate RealInnerProductSpace
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096
variable {V : Set Plane} {a : Smooth}

theorem factor (ho : IsOpen V) (ha : Inside V a) {q : Wave 2}
    (hq : ContDiffOn ℝ (↑(⊤:ℕ∞)) q V) :
    ∃ b : Smooth, Inside V b ∧ ∀ x, b x = a x * q x := by
  have hc : ContDiff ℝ (↑(⊤:ℕ∞)) (⇑a * q) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ tsupport ⇑a
    · exact (a.smooth _).contDiffAt.mul (hq.contDiffAt (ho.mem_nhds (ha.2 hx)))
    apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [zero_away hx] with y hy
    rw [Pi.mul_apply,hy,zero_mul]
  have hs : HasCompactSupport (⇑a * q) := ha.1.mul_right
  refine ⟨hs.toSchwartzMap hc,ha.mono ?_,fun x => rfl⟩
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hn
  apply hx
  change a x * q x = 0
  rw [image_eq_zero_of_notMem_tsupport hn,zero_mul]

theorem localized_potential (ho : IsOpen V) (ha : Inside V a) (u q : Square)
    (Q : Wave 2) (hQ : ContDiffOn ℝ (↑(⊤:ℕ∞)) Q V)
    (he : ⇑q =ᵐ[volume.restrict V] fun x => Q x * u x) :
    ∃ b : Smooth, Inside V b ∧ localize a (bar q) = localize b (bar u) := by
  obtain ⟨b,hb,eq⟩ := factor ho ha
    (Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn hQ)
  refine ⟨b,hb,?_⟩
  ext φ
  change (bar q : DistField) (times a φ) = (bar u : DistField) (times b φ)
  rw [Lp.toTemperedDistribution_apply,Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [bar_ae u,bar_ae q,(ae_restrict_iff' ho.measurableSet).mp he] with x hu hq hx
  rw [hu,hq,times_apply,times_apply,eq,smul_eq_mul,smul_eq_mul]
  change _ = a x * conj (Q x) * φ x * conj (u x)
  by_cases h : x ∈ tsupport ⇑a
  · rw [hx (ha.2 h),map_mul]
    ring
  simp [image_eq_zero_of_notMem_tsupport h]

theorem localized_source (ho : IsOpen V) (ha : Inside V a) (g : Smooth) :
    ∃ b : Smooth, localize a (bar (value g)) = (b : DistField) := by
  obtain ⟨b,_,eq⟩ := factor ho ha
    ((Complex.conjCLE.toContinuousLinearMap.contDiff.comp (g.smooth _)).contDiffOn)
  refine ⟨b,?_⟩
  ext φ
  change (bar (value g) : DistField) (times a φ) = (b : DistField) φ
  simp only [Lp.toTemperedDistribution_apply,SchwartzMap.coe_apply]
  apply integral_congr_ae
  filter_upwards [bar_ae (value g),value_ae g] with x hx he
  rw [hx,he,times_apply,eq,smul_eq_mul,smul_eq_mul]
  change _ = φ x * (a x * conj (g x))
  ring

end Rotating.Energy.Interior
#print axioms Rotating.Energy.Interior.localized_potential
#print axioms Rotating.Energy.Interior.localized_source
