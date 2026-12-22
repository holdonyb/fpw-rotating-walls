import VolumeSplit

noncomputable section
namespace Rotating
open MeasureTheory Set Real

def upperPlane := (univ : Set ℝ) ×ˢ Ioi (0 : ℝ)
def positiveAngles := Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) π

theorem half_plane (g : ℝ × ℝ → ℂ) :
    (∫ p in upperPlane, g p) =
      ∫ p in positiveAngles, p.1 • g (p.1 * cos p.2,p.1 * sin p.2) := by
  have ha : MeasurableSet upperPlane := MeasurableSet.univ.prod measurableSet_Ioi
  have hb : MeasurableSet positiveAngles := measurableSet_Ioi.prod measurableSet_Ioo
  have hs : positiveAngles ⊆ polarCoord.target := by
    intro p hp
    exact ⟨hp.1,lt_trans (neg_lt_zero.mpr pi_pos) hp.2.1,hp.2.2⟩
  let h := fun p : ℝ × ℝ => p.1 • g (p.1 * cos p.2,p.1 * sin p.2)
  have eq : (∫ p in polarCoord.target, positiveAngles.indicator h p) =
      ∫ p in positiveAngles, h p := by
    rw [setIntegral_indicator hb,inter_eq_self_of_subset_right hs]
  rw [← integral_indicator ha,← integral_comp_polarCoord_symm,← eq]
  apply setIntegral_congr_fun polarCoord.open_target.measurableSet
  intro p hp
  obtain ⟨hr,hθ,hπ⟩ := (show 0 < p.1 ∧ -π < p.2 ∧ p.2 < π from hp)
  change p.1 • upperPlane.indicator g (polarCoord.symm p) = positiveAngles.indicator h p
  by_cases ht : 0 < p.2
  · have h1 : polarCoord.symm p ∈ upperPlane :=
      ⟨mem_univ _,mul_pos hr (sin_pos_of_pos_of_lt_pi ht hπ)⟩
    rw [indicator_of_mem h1,indicator_of_mem (show p ∈ positiveAngles from ⟨hr,ht,hπ⟩)]
    rfl
  · have h1 : polarCoord.symm p ∉ upperPlane := fun h' =>
      (mul_nonpos_of_nonneg_of_nonpos hr.le
        (sin_nonpos_of_nonpos_of_neg_pi_le (le_of_not_gt ht) hθ.le)).not_gt h'.2
    rw [indicator_of_notMem h1,smul_zero,
      indicator_of_notMem (show p ∉ positiveAngles from fun h' => ht h'.2.1)]

def polarWeight (n : ℕ) (g : ℝ → ℝ → ℂ) (p : ℝ × ℝ) :=
  (p.1:ℂ) * ((p.1*sin p.2 : ℝ):ℂ)^(n-1) * g (p.1*cos p.2) (p.1*sin p.2)

theorem polar_slice {n : ℕ} (hn : 1 ≤ n) (g : ℝ → ℝ → ℂ)
    (hi : Integrable (fun x : Point (n+1) => g (x 0) ‖transverse x‖))
    (hw : IntegrableOn (fun p : ℝ × ℝ => (p.2:ℂ)^(n-1) * g p.1 p.2) upperPlane) :
    (∫ x : Point (n+1), g (x 0) ‖transverse x‖) =
      (angularArea (n+2):ℂ) * ∫ p in positiveAngles, polarWeight n g p := by
  let w := fun p : ℝ × ℝ => (p.2:ℂ)^(n-1) * g p.1 p.2
  have eq : (∫ p in upperPlane, w p) =
      ∫ a, ∫ r in Ioi (0:ℝ), (r:ℂ)^(n-1) * g a r := by
    simpa only [setIntegral_univ] using! setIntegral_prod w (s := univ) (t := Ioi 0) hw
  rw [sliced_volume hn g hi,← eq,half_plane]
  simp only [w,Complex.real_smul,polarWeight,mul_assoc]

end Rotating
#print axioms Rotating.polar_slice
