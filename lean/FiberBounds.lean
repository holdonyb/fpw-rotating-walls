import VolumeReturn
noncomputable section
namespace Rotating
open MeasureTheory Real Set Metric
variable {n : ℕ} {v : ℝ → ℝ → ℂ} {s x a : ℝ}

theorem section_norm (i : Fin n) (s b : ℝ) (hb : 0 ≤ b) :
    ‖transverse (sectionPoint i s b)‖ = b := by
  have h : transverse (sectionPoint i s b) = b • EuclideanSpace.single i 1 := by
    ext j
    simp [transverse,sectionPoint]
  rw [h,norm_smul]
  simp [abs_of_nonneg hb]

theorem slice_data (hc : Continuous (revolve (n := n+1) v))
    (hs : HasCompactSupport (revolve (n := n+1) v)) (s : ℝ) :
    ContinuousOn (v s) (Ici 0) ∧ ∃ M : ℝ, 0 < M ∧ ∀ b > M, v s b = 0 := by
  let p := fun b => sectionPoint (0:Fin (n+1)) s b
  have he (b) (hb : 0 ≤ b) : v s b = revolve v (p b) := by
    rw [revolve,show ‖transverse (p b)‖ = b from section_norm _ _ _ hb]
    simp [p,sectionPoint]
  have hp : Continuous p := by unfold p sectionPoint;fun_prop
  obtain ⟨R,hR⟩ := hs.isBounded.subset_closedBall (0 : Point (n+2))
  refine ⟨(hc.comp hp).continuousOn.congr (fun b hb => he b hb),
    max R 1,by positivity,?_⟩
  intro b hb
  have h1 := (le_max_left R 1).trans_lt hb
  have h2 : 0 ≤ b := le_trans (by positivity) hb.le
  rw [he b h2]
  apply image_eq_zero_of_notMem_tsupport
  intro h
  have hh := hR h
  rw [mem_closedBall,dist_zero_right] at hh
  have ht := transverse_sq (p b)
  rw [show ‖transverse (p b)‖ = b from section_norm _ _ _ h2] at ht
  nlinarith [norm_nonneg (p b),sq_nonneg (p b 0)]

theorem integrable_slices (hn : 1 ≤ n) (hc : Continuous (revolve (n := n+1) v))
    (hs : HasCompactSupport (revolve (n := n+1) v)) (ha : 0 < a) (hx : x ≠ s) :
    IntegrableOn (fun p : ℝ × ℝ => (p.2:ℂ)^(n-1) * sliceG n (v s) (x-s) a p.1 p.2) upperPlane ∧
    IntegrableOn (polarWeight n (sliceG n (v s) (x-s) a)) positiveAngles := by
  obtain ⟨hv,M,hM,hvM⟩ := slice_data hc hs s
  let g := sliceG n (v s) (x-s) a
  have hG : Continuous (Function.uncurry g) := by
    have h0 : 0 < (x-s)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hx)
    have h1 : Continuous (fun p : ℝ × ℝ => v s (√(p.1^2+p.2^2))) :=
      hv.comp_continuous (by fun_prop) (fun _ => sqrt_nonneg _)
    have h2 : ContinuousOn (green (n+2)) (Ioi 0) :=
      ((profile (n+2) (by omega)).smooth 0).1.continuousOn
    exact h1.mul (h2.comp_continuous (by fun_prop :
      Continuous (fun p : ℝ × ℝ => √((x-s)^2+(a-p.1)^2+p.2^2)))
      (fun _ => sqrt_pos_of_pos (by positivity)))
  have hw : Continuous (fun p : ℝ × ℝ => (p.2:ℂ)^(n-1) * g p.1 p.2) :=
    Continuous.mul (by fun_prop) hG
  have hp : Continuous (polarWeight n g) := by
    have h := hG.comp (show Continuous (fun p : ℝ × ℝ => (p.1*cos p.2,p.1*sin p.2)) by fun_prop)
    exact Continuous.mul (by fun_prop) h
  constructor
  · apply (hw.continuousOn.integrableOn_compact
      ((isCompact_Icc (a := -M) (b := M)).prod (isCompact_Icc (a := 0) (b := M)))).of_forall_sdiff_eq_zero
      (MeasurableSet.univ.prod measurableSet_Ioi)
    intro p hh
    have hb : M < √(p.1^2+p.2^2) := by
      by_contra! h
      have h1 := sq_sqrt (show 0 ≤ p.1^2+p.2^2 by positivity)
      have h2 := pow_le_pow_left₀ (sqrt_nonneg _) h 2
      exact hh.2 ⟨⟨by nlinarith [sq_nonneg p.2],by nlinarith [sq_nonneg p.2]⟩,
        (show 0 < p.2 from hh.1.2).le,by nlinarith [sq_nonneg p.1]⟩
    simp [g,sliceG,hvM _ hb]
  · apply (hp.continuousOn.integrableOn_compact
      ((isCompact_Icc (a := 0) (b := M)).prod (isCompact_Icc (a := 0) (b := π)))).of_forall_sdiff_eq_zero
      (measurableSet_Ioi.prod measurableSet_Ioo)
    intro p hh
    have h1 : 0 < p.1 := hh.1.1
    have hb : M < p.1 := lt_of_not_ge fun h =>
      hh.2 ⟨⟨h1.le,h⟩,hh.1.2.1.le,hh.1.2.2.le⟩
    change polarWeight n (sliceG n (v s) (x-s) a) (p.1,p.2) = 0
    rw [sliceG_polar hn (v s) (x-s) ha h1,hvM _ hb]
    ring

end Rotating
#print axioms Rotating.integrable_slices
