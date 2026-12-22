import Mollify
import ChartEnergy
noncomputable section
namespace Rotating.Energy.Approx
open MeasureTheory Filter Topology Set Metric Regular
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096
variable {Ω : Set Plane} {f : Wave 2}

def average (i : ℕ) (f : Wave 2) : Wave 2 :=
  convolution ((bump i).normed volume) f (ContinuousLinearMap.lsmul ℝ ℝ) volume

theorem support (i : ℕ) :
    tsupport (average i f) ⊆ cthickening (bump i).rOut (tsupport f) := by
  refine closure_minimal ?_ isClosed_cthickening
  intro x hx
  apply thickening_subset_cthickening
  by_contra h
  have hz (y : Plane) (hy : y ∈ ball x (bump i).rOut) : f y = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hy' => h (mem_thickening_iff.mpr
      ⟨y,hy',by rwa [dist_comm]⟩))
  have he : f x = 0 := hz _ (mem_ball_self (bump i).rOut_pos)
  exact hx ((ContDiffBump.normed_convolution_eq_right (μ := volume) (φ := bump i)
    (fun y hy => (hz y hy).trans he.symm)).trans he)

theorem inside (ho : IsOpen Ω) (hs : HasCompactSupport f) (hf : tsupport f ⊆ Ω) :
    ∀ᶠ i in atTop, tsupport (average i f) ⊆ Ω := by
  obtain ⟨r,hr,hb⟩ := IsCompact.exists_thickening_subset_open hs ho hf
  filter_upwards [shrinks.eventually (gt_mem_nhds hr)] with i hi
  exact (support i).trans ((cthickening_subset_thickening' hr hi _).trans hb)

theorem uniform (hc : Continuous f) (hs : HasCompactSupport f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ x, dist (average i f x) (f x) ≤ ε := by
  obtain ⟨r,hr,hb⟩ := IsCompact.exists_isCompact_cthickening (s := tsupport f) hs
  obtain ⟨δ,hδ,he⟩ := Metric.uniformContinuousOn_iff.mp
    (hb.uniformContinuousOn_of_continuous hc.continuousOn) ε hε
  filter_upwards [shrinks.eventually (gt_mem_nhds (lt_min hr hδ))] with i hi
  intro x
  apply ContDiffBump.dist_normed_convolution_le hc.aestronglyMeasurable
  intro y hy
  have h : dist y x < min r δ := (mem_ball.mp hy).trans hi
  by_cases hz : y ∈ tsupport f ∨ x ∈ tsupport f
  · have hh : y ∈ cthickening r (tsupport f) ∧ x ∈ cthickening r (tsupport f) := by
      rcases hz with h'|h'
      · exact ⟨self_subset_cthickening _ h',thickening_subset_cthickening _ _
          (mem_thickening_iff.mpr ⟨y,h',by rw [dist_comm];exact (lt_min_iff.mp h).1⟩)⟩
      exact ⟨thickening_subset_cthickening _ _
          (mem_thickening_iff.mpr ⟨x,h',(lt_min_iff.mp h).1⟩),self_subset_cthickening _ h'⟩
    exact (he y hh.1 x hh.2 (lt_min_iff.mp h).2).le
  rw [image_eq_zero_of_notMem_tsupport (not_or.mp hz).1,
    image_eq_zero_of_notMem_tsupport (not_or.mp hz).2,dist_self]
  exact hε.le

theorem convergence (hc : Continuous f) (hs : HasCompactSupport f)
    (v : ℕ → Square) (u : Square) (hv : ∀ i, ⇑(v i) =ᵐ[volume] average i f)
    (hu : ⇑u =ᵐ[volume] f) : Tendsto v atTop (𝓝 u) := by
  obtain ⟨r,hr,hb⟩ := IsCompact.exists_isCompact_cthickening (s := tsupport f) hs
  let K := cthickening r (tsupport f)
  let g := K.indicator (fun _ => (1:ℝ))
  have hg : MemLp g 2 volume := memLp_indicator_const 2 hb.measurableSet 1
    (Or.inr hb.measure_lt_top.ne)
  let G := hg.toLp g
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let d := ε / (‖G‖+1)
  have hd : 0 < d := by unfold d; positivity
  filter_upwards [uniform hc hs hd,shrinks.eventually (gt_mem_nhds hr)] with i hi hi'
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (Lp.norm_le_mul_norm_of_ae_le_mul (c := d) (g := G) ?_) ?_
  · filter_upwards [hv i,hu,hg.coeFn_toLp,Lp.coeFn_sub (v i) u] with x h1 h2 h3 h4
    change G x = _ at h3
    rw [h4,Pi.sub_apply,h1,h2,h3,← dist_eq_norm]
    by_cases hx : x ∈ K
    · simpa [g,hx] using hi x
    have h1' : x ∉ tsupport (average i f) :=
      fun h => hx (cthickening_mono (le_of_lt hi') _ (support i h))
    have h2' : x ∉ tsupport f := fun h => hx (self_subset_cthickening _ h)
    rw [image_eq_zero_of_notMem_tsupport h1',image_eq_zero_of_notMem_tsupport h2',dist_self]
    exact mul_nonneg hd.le (norm_nonneg _)
  · exact (mul_lt_mul_of_pos_left (lt_add_one ‖G‖) hd).trans_eq
      (div_mul_cancel₀ ε (by positivity))

end Rotating.Energy.Approx
#print axioms Rotating.Energy.Approx.convergence
