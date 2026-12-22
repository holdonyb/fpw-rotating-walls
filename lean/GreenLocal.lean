import RingMass
import PDETest

noncomputable section
namespace Rotating
open MeasureTheory Filter Topology Set Metric
variable {n : ℕ}

def fundamental (n : ℕ) : Wave n := onRadius (green n) 0

theorem green_local (hn : 2 ≤ n) : LocallyIntegrable (fundamental n) := by
  haveI : NeZero n := ⟨by omega⟩
  have hA := Complex.ofReal_ne_zero.mpr (area_pos (n := n) (by omega)).ne'
  have hc : ContinuousOn (fun r : ℝ => r^(n-1) • green n r) (Ici 0) := by
    intro r hr
    rcases eq_or_lt_of_le (show 0 ≤ r from hr) with h|h
    · subst r
      rw [← continuousWithinAt_Ioi_iff_Ici,ContinuousWithinAt,zero_pow (by omega : n-1 ≠ 0),
        zero_smul]
      have ht := (green_unit_pole n hn).1.div_const (angularArea (n+2):ℂ)
      rw [zero_div] at ht
      apply ht.congr'
      filter_upwards with y
      rw [poleValue,Complex.real_smul,Complex.ofReal_pow]
      field_simp
    · exact (((continuousAt_id.pow _).smul
        ((profile n hn).first r h).continuousAt)).continuousWithinAt
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R,hR⟩ := hK.isBounded.subset_ball (0 : Point n)
  apply IntegrableOn.mono_set _ hR
  have hf : fundamental n = fun x => green n ‖x‖ := by funext x; simp [fundamental,onRadius]
  rw [hf,integrableOn_fun_norm_addHaar volume (f := green n),finrank_euclideanSpace,Fintype.card_fin]
  exact ((hc.mono (show Icc (0:ℝ) R ⊆ Ici 0 from Icc_subset_Ici_self)).integrableOn_Icc).mono_set Ioo_subset_Icc_self

def partialD (i : Fin n) (f : Wave n) : Wave n :=
  fun x => fderiv ℝ f x (EuclideanSpace.single i 1)

theorem partial_one {φ : Wave n} (hc : ContDiff ℝ 2 φ) (i : Fin n) :
    ContDiff ℝ 1 (partialD i φ) :=
  (hc.contDiff_fderiv_apply (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).comp
    (contDiff_id.prodMk contDiff_const)

theorem lap_compact {φ : Wave n} (hc : ContDiff ℝ 2 φ) (hs : HasCompactSupport φ) :
    Continuous (lap φ) ∧ HasCompactSupport (lap φ) := by
  let f := fun i => partialD i (partialD i φ)
  have he : lap φ = ∑ i, f i := by funext x; rw [Finset.sum_apply]; rfl
  rw [he]
  have h1 (i) : Continuous (f i) :=
    ((partial_one hc i).continuous_fderiv_apply (by simp)).comp
      (continuous_id.prodMk continuous_const)
  have h2 (i) : HasCompactSupport (f i) :=
    (hs.fderiv_apply ℝ _).fderiv_apply ℝ _
  constructor
  · simpa only [← Finset.sum_apply] using continuous_finsetSum Finset.univ (fun i _ => h1 i)
  · generalize (Finset.univ : Finset (Fin n)) = t
    induction t using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact HasCompactSupport.of_support_subset_isCompact isCompact_empty (by simp)
    | @insert i t h ih =>
      rw [Finset.sum_insert h]
      exact (h2 i).add ih

end Rotating
#print axioms Rotating.green_local