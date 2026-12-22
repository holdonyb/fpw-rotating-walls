import EnergyFreq
noncomputable section
namespace Rotating.Energy
open MeasureTheory Metric Filter Topology Set SchwartzMap FourierTransform
open scoped Real RealInnerProductSpace
variable {K : Set Plane}

theorem L1_cap {f : Smooth} (hK : IsCompact K) (hs : tsupport f ⊆ K) :
    (∫ x, ‖f x‖) ≤ volume.real K + ‖f.toLp 2‖^2 := by
  have hi : Integrable (K.indicator (fun _ => (1:ℝ))) volume :=
    (integrableOn_const hK.measure_lt_top.ne).integrable_indicator hK.measurableSet
  have h := integral_mono f.integrable.norm (hi.add (square_int f)) (by
    intro x
    simp only [Pi.add_apply]
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      nlinarith [sq_nonneg (‖f x‖-1)]
    rw [indicator_of_notMem hx,image_eq_zero_of_notMem_tsupport (mt (@hs x) hx)]
    simp)
  rwa [integral_add' hi (square_int f),integral_indicator hK.measurableSet,
    setIntegral_const,smul_eq_mul,mul_one,square_integral] at h

def phase (K : Set Plane) : C(Plane × K,ℂ) :=
  ⟨fun p => (𝐞 (-⟪p.2.val,p.1⟫) : ℂ), by
    exact (continuous_subtype_val : Continuous (fun z : _root_.Circle => (z : ℂ))).comp (Real.continuous_fourierChar.comp
      ((continuous_snd.subtype_val.inner continuous_fst).neg))⟩

theorem four_gap [CompactSpace K] (f : Smooth) (hs : tsupport f ⊆ K) (x y : Plane) :
    ‖𝓕 f x - 𝓕 f y‖ ≤ ‖(phase K).curry x - (phase K).curry y‖ * ∫ t, ‖f t‖ := by
  rw [fourier_coe,Real.fourier_eq,Real.fourier_eq,
    ← integral_sub ((Real.fourierIntegral_convergent_iff _).mpr f.integrable)
      ((Real.fourierIntegral_convergent_iff _).mpr f.integrable),← integral_const_mul]
  apply norm_integral_le_of_norm_le (f.integrable.norm.const_mul _)
  filter_upwards with t
  by_cases ht : t ∈ K
  · change ‖(𝐞 (-⟪t,x⟫) : ℂ) * f t - (𝐞 (-⟪t,y⟫) : ℂ) * f t‖ ≤ _
    rw [← sub_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right (((phase K).curry x -
      (phase K).curry y).norm_coe_le_norm ⟨t,ht⟩) (norm_nonneg _)
  rw [image_eq_zero_of_notMem_tsupport (mt (@hs t) ht)]
  simp

def window (R : ℝ) (f : Smooth) : C(closedBall (0:Plane) R,ℂ) :=
  ⟨fun x => 𝓕 f x.val, (𝓕 f).continuous.comp continuous_subtype_val⟩

theorem low_total (R : ℝ) (hK : IsCompact K) (A : Set Smooth)
    (hs : ∀ f ∈ A, tsupport f ⊆ K)
    (hb : ∀ f ∈ A, ‖f.toLp 2‖ ≤ 2) :
    TotallyBounded (window R '' A) := by
  letI := isCompact_iff_compactSpace.mp hK
  let B := volume.real K + 4
  have cap (f) (hf : f ∈ A) : (∫ x, ‖f x‖) ≤ B :=
    (L1_cap hK (hs f hf)).trans (add_le_add le_rfl (by nlinarith [hb f hf,norm_nonneg (f.toLp 2)]))
  let X := ↥(closedBall (0:Plane) R)
  let j := ContinuousMap.isometryEquivBoundedOfCompact X ℂ
  let U := j '' (window R '' A)
  have hc : ∀ g x, g ∈ U → g x ∈ closedBall (0:ℂ) B := by
    rintro _ x ⟨_,⟨f,hf,rfl⟩,rfl⟩
    rw [mem_closedBall,dist_zero_right]
    exact (norm_fourier_apply_le_toLp_one f x.val).trans (by rw [norm_toLp_one];exact cap f hf)
  have he : Equicontinuous (fun g : U => (g.val : X → ℂ)) := by
    intro x
    apply Metric.equicontinuousAt_iff.mpr
    intro ε hε
    have h0 : Continuous (fun y : X =>
        ‖(phase K).curry x.val - (phase K).curry y.val‖ * B) := by fun_prop
    have hh : ∀ᶠ y in 𝓝 x, ‖(phase K).curry x.val - (phase K).curry y.val‖ * B < ε :=
      (h0.tendsto x).eventually_lt_const (by simpa using hε)
    obtain ⟨δ,hδ,hb'⟩ := Metric.mem_nhds_iff.mp hh
    refine ⟨δ,hδ,?_⟩
    rintro y hy ⟨_,_,⟨f,hf,rfl⟩,rfl⟩
    rw [dist_eq_norm]
    exact (four_gap f (hs f hf) x.val y.val).trans_lt
      ((mul_le_mul_of_nonneg_left (cap f hf) (norm_nonneg _)).trans_lt (hb' hy))
  have h := BoundedContinuousFunction.arzela_ascoli _ (isCompact_closedBall _ _) U hc he
  apply (h.image j.symm.continuous).totallyBounded.subset
  intro x hx
  exact ⟨j x,subset_closure ⟨x,hx,rfl⟩,j.symm_apply_apply x⟩

end Rotating.Energy
#print axioms Rotating.Energy.low_total
