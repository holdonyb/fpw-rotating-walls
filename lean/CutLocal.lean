import CutProduct

noncomputable section
namespace Rotating
open Filter Topology Set MeasureTheory
variable {n : ℕ} {u v : Wave n} {x : Point n}

theorem lap_sub_at (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    lap (u-v) x = lap u x - lap v x := by
  have h := lap_add_at (hu.sub hv) hv
  change lap (u-v+v) x = lap (u-v) x + lap v x at h
  rw [sub_add_cancel] at h
  exact eq_sub_iff_add_eq.mpr h.symm

theorem local_constant_source {c : ℂ} (h : u =ᶠ[𝓝 x] fun _ => c) (v : Wave n) :
    cutSource u v x = 0 := by
  have he (i : Fin n) : partialD i u =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [h.eventuallyEq_nhds] with y hy
    simp [partialD,hy.fderiv_eq]
  have h0 : lap u x = 0 := by
    change ∑ i, partialD i (partialD i u) x = 0
    apply Finset.sum_eq_zero
    intro i _
    rw [partialD,(he i).fderiv_eq]
    simp
  simp [cutSource,h0,fun i => (he i).self_of_nhds]

theorem zero_away (h : x ∉ tsupport u) : u =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [(isClosed_tsupport u).isOpen_compl.mem_nhds h] with y hy
  exact image_eq_zero_of_notMem_tsupport hy

theorem regular_source (hu : ContDiff ℝ 4 u) (hs : HasCompactSupport u)
    (hv : ∀ y, (∃ c : ℂ, u =ᶠ[𝓝 y] fun _ => c) ∨ ContDiffAt ℝ 3 v y) :
    ContDiff ℝ 2 (-(cutSource u v)) ∧ HasCompactSupport (-(cutSource u v)) := by
  constructor
  · apply contDiff_iff_contDiffAt.mpr
    intro y
    rcases hv y with ⟨c,h⟩ | h
    · apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
      filter_upwards [h.eventuallyEq_nhds] with t ht
      simp [local_constant_source ht]
    have h1 (i : Fin n) : ContDiffAt ℝ 3 (partialD i u) y :=
      (hu.contDiffAt.fderiv_right (by norm_num : (3 : WithTop ℕ∞)+1 ≤ 4)).clm_apply contDiffAt_const
    have h2 (i : Fin n) : ContDiffAt ℝ 2 (partialD i (partialD i u)) y :=
      ((h1 i).fderiv_right (by norm_num : (2 : WithTop ℕ∞)+1 ≤ 3)).clm_apply contDiffAt_const
    have h3 (i : Fin n) : ContDiffAt ℝ 2 (partialD i v) y :=
      (h.fderiv_right (by norm_num : (2 : WithTop ℕ∞)+1 ≤ 3)).clm_apply contDiffAt_const
    have h4 : ContDiffAt ℝ 2 (lap u) y := ContDiffAt.sum (fun i _ => h2 i)
    exact ((h4.mul (h.of_le (by norm_num))).add (ContDiffAt.sum fun i _ =>
      (contDiffAt_const.mul ((h1 i).of_le (by norm_num))).mul (h3 i))).neg.neg
  · apply HasCompactSupport.of_support_subset_isCompact (K := tsupport u) hs
    intro y hy
    by_contra h
    exact hy (by simp [local_constant_source (zero_away h)])

end Rotating
#print axioms Rotating.regular_source
