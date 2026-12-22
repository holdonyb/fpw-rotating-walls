import EnergyBand
noncomputable section
namespace Rotating.Energy
open MeasureTheory Set Metric Shell

def pair : Plane ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

theorem pair_volume : MeasurePreserving pair :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
    (volume_preserving_finTwoArrow ℝ)

theorem plane_integral (g : Plane → ℂ) (hi : Integrable g) :
    (∫ z, g z) = ∫ x, ∫ y, g (pair.symm (x,y)) := by
  have he := pair_volume.symm.integral_comp' g
  have hs := (pair_volume.symm.integrable_comp_emb pair.symm.measurableEmbedding).mpr hi
  exact he.symm.trans (integral_prod _ hs)

theorem shift {R : ℝ} {K : Set Plane} (hk : IsCompact K)
    (hR : ∀ z ∈ K, 0 < R + z 1) (G : ℝ → ℝ → ℂ)
    (h0 : ∀ z : Plane, z ∉ K → 0 < R + z 1 → G (z 0) (R + z 1) = 0)
    (hc : ContinuousOn (fun z : Plane => G (z 0) (R+z 1)) K) :
    (∫ x, ∫ b in Ioi (0:ℝ), G x b) = ∫ z : K, G (z.val 0) (R+z.val 1) ∂area K := by
  let g := fun z : Plane => G (z 0) (R+z 1)
  have eq := (subplane hk).integral_comp (MeasurableEmbedding.subtype_coe hk.measurableSet) g
  change _ = ∫ z : K, g z.val ∂area K
  rw [eq,← integral_indicator hk.measurableSet,
    plane_integral _ ((hc.integrableOn_compact hk).integrable_indicator hk.measurableSet)]
  apply integral_congr_ae
  filter_upwards with x
  rw [← integral_indicator measurableSet_Ioi,
    ← integral_add_left_eq_self ((Ioi 0).indicator (G x)) R]
  apply integral_congr_ae
  filter_upwards with y
  let z := pair.symm (x,y)
  have he : z 0 = x := congrArg Prod.fst (pair.apply_symm_apply (x,y))
  have he' : z 1 = y := congrArg Prod.snd (pair.apply_symm_apply (x,y))
  change _ = K.indicator g z
  by_cases hz : z ∈ K
  · rw [indicator_of_mem hz,indicator_of_mem (show R+y ∈ Ioi 0 by rw [← he'];exact hR z hz)]
    simp only [g,he,he']
  rw [indicator_of_notMem hz]
  by_cases hy : R+y ∈ Ioi 0
  · rw [indicator_of_mem hy,← he,← he']
    exact h0 z hz (by rwa [he'])
  rw [indicator_of_notMem hy]

end Rotating.Energy
#print axioms Rotating.Energy.shift
