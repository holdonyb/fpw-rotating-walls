import PullGradient
noncomputable section
namespace Rotating.Energy.Coordinates
open Set MeasureTheory Filter Topology Metric Pull Meridian Mask
open scoped RealInnerProductSpace
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096
variable {Ω V : Set Plane} {F : Plane ≃ₜ Plane} {D : MatrixField}

theorem continuous_J (hF : ContDiff ℝ 1 F) : Continuous (J F) := by
  have h (i j : Fin 2) : Continuous (fun x => mat F x i j) :=
    (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).continuous.comp
      ((hF.continuous_fderiv_apply (by simp)).comp (continuous_id.prodMk continuous_const))
  unfold J
  simp_rw [jacobian,jac]
  exact (((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))).abs

theorem compact_test_force (φ : Smooth) (hs : HasCompactSupport ⇑φ) :
    HasCompactSupport ⇑(Ptest φ + φ : Smooth) := by
  have hh : HasCompactSupport ⇑(Ptest φ) :=
    IsCompact.of_isClosed_subset hs (isClosed_tsupport _) (test_support φ)
  exact hh.add hs

theorem closed_energy (hF : ContDiff ℝ 1 F) (hi : ContDiff ℝ 1 F.symm)
    (ha : Aligned F D) (hp : ∀ᵐ x, 0 < detAt D x) (hd : IsUnit (detOp D))
    (u : H univ) (φ : Smooth) (hs : HasCompactSupport ⇑φ) (t : H Ω)
    (ht : ∀ i, ⇑(derivative Ω i t) =ᵐ[volume] partialD i (⇑φ ∘ F)) :
    energy D u t =
      ∫ x, ⟪restrictValue univ u x,J F x • (Ptest φ + φ : Smooth) (F x)⟫ := by
  let G := J F • (⇑(Ptest φ + φ : Smooth) ∘ F)
  have hc : Continuous G := (continuous_J hF).smul ((Ptest φ + φ : Smooth).continuous.comp F.continuous)
  have hk : HasCompactSupport G := ((compact_test_force φ hs).comp_homeomorph F).smul_left
  have hl : MemLp G 2 volume := hc.memLp_of_hasCompactSupport hk
  let v := hl.toLp G
  have eq (z : H univ) : ⟪restrictValue univ z,v⟫ =
      ∫ x, ⟪restrictValue univ z x,J F x • (Ptest φ + φ : Smooth) (F x)⟫ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hl.coeFn_toLp] with x hx
    exact congrArg (inner ℝ (restrictValue univ z x)) hx
  rw [← eq]
  have he : Continuous (fun z => energy D z t) := by
    unfold energy
    apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro j _
    exact ((principalPart D i j).continuous.comp (derivative univ j).continuous).inner continuous_const
  refine graph_induction (p := fun z => energy D z t = ⟪restrictValue univ z,v⟫)
    (isClosed_eq he ((restrictValue univ).continuous.inner continuous_const)) ?_ u
  intro f hf
  rw [eq,smooth_energy hF hi ha hp hd f φ hs t ht]
  apply integral_congr_ae
  filter_upwards [value_ae f] with x hx
  exact congrArg (fun a : ℂ => ⟪a,J F x • (Ptest φ + φ : Smooth) (F x)⟫) hx.symm

theorem physical_energy (hF : ContDiff ℝ 1 F) (hi : ContDiff ℝ 1 F.symm)
    (ha : Aligned F D) (hp : ∀ᵐ x, 0 < detAt D x) (hd : IsUnit (detOp D))
    (u : H univ) (φ : Smooth) (hs : HasCompactSupport ⇑φ) (hφ : tsupport ⇑φ ⊆ V) (t : H Ω)
    (ht : ∀ i, ⇑(derivative Ω i t) =ᵐ[volume] partialD i (⇑φ ∘ F))
    (field : Square) (hu : ∀ᵐ x, F x ∈ V → restrictValue univ u x = field (F x)) :
    energy D u t = ⟪value (Ptest φ),field⟫ + ⟪field,value φ⟫ := by
  rw [closed_energy hF hi ha hp hd u φ hs t ht,real_inner_comm field (value (Ptest φ)),
    ← inner_add_right,← map_add,L2.inner_def]
  have he : (∫ x, ⟪field x,value (Ptest φ + φ) x⟫) =
      ∫ x, ⟪field x,(Ptest φ + φ : Smooth) x⟫ := by
    apply integral_congr_ae
    filter_upwards [value_ae (Ptest φ + φ)] with x hx
    rw [hx]
  rw [he,
    change hF (fun x => ⟪field x,(Ptest φ + φ : Smooth) x⟫)]
  apply integral_congr_ae
  filter_upwards [hu] with x hx
  rw [real_inner_smul_right]
  by_cases h : F x ∈ V
  · rw [hx h]
  have h1 : F x ∉ tsupport ⇑φ := mt (@hφ (F x)) h
  rw [add_apply,image_eq_zero_of_notMem_tsupport (mt (@test_support φ (F x)) h1),
    image_eq_zero_of_notMem_tsupport h1,zero_add,inner_zero_right,inner_zero_right]

end Rotating.Energy.Coordinates
#print axioms Rotating.Energy.Coordinates.physical_energy
