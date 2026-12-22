import RimRealization

noncomputable section
namespace Rotating.Energy.Coordinates
open Set MeasureTheory Filter Topology Metric Pull Meridian Mask Shell Weak
open scoped RealInnerProductSpace
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096
variable {Ω V : Set Plane} {F : Plane ≃ₜ Plane} {D : MatrixField}

theorem flat_mass (hF : ContDiff ℝ 1 F) (ha : Aligned F D)
    (hp : ∀ᵐ x, 0 < detAt D x) (n : ℕ) (y β : Coef)
    (u : H univ) (φ : Smooth) (hφ : tsupport ⇑φ ⊆ V) (t : H Ω)
    (ht : ⇑(restrictValue Ω t) =ᵐ[volume] (⇑φ ∘ F))
    (field : Square) (hu : ∀ᵐ x, F x ∈ V → restrictValue univ u x = field (F x)) :
    ⟪volumePart D (strength n) 0 y β (restrictValue univ u),restrictValue Ω t⟫ =
      -⟪field,value φ⟫ := by
  have he : ⟪field,value φ⟫ = ∫ x, ⟪field x,φ x⟫ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [value_ae φ] with x hx
    rw [hx]
  rw [he,change hF (fun x => ⟪field x,φ x⟫),← integral_neg,
    (mass_action D (strength n) 0 y β (by simp) (by simp)).pair]
  apply integral_congr_ae
  filter_upwards [abs_det ha hp,hu,ht] with x hx hx' ht'
  rw [ht',Function.comp_apply]
  by_cases h : F x ∈ V
  · simp [massAt,hx,hx' h]
    ring
  rw [image_eq_zero_of_notMem_tsupport (mt (@hφ (F x)) h),inner_zero_right,inner_zero_right,
    mul_zero,neg_zero]

variable {M : TurnControl → MatrixField} {Y : TurnControl → Coef} {z : TurnControl}

theorem flat_transport {n : ℕ} {c : ContDiffBump (0:Plane)} {k : Mask} {β : Coef}
    {l : TurnControl → Bundle} (u : H Ω) (w : Wave 2)
    (hF : ContDiff ℝ 1 F) (hi : ContDiff ℝ 1 F.symm)
    (ho : IsOpen Ω) (op : IsOpen V) (hV : Bornology.IsBounded V) (hsub : F ⁻¹' V ⊆ Ω)
    (hk : ∀ x, F x ∈ V → k.a x = 1) (he : EqOn F id (annulus c.rIn c.rOut))
    (ha : Aligned F (M z)) (hz : z.2 = 0)
    (hg : Regular (M z) (Y z) z.2)
    (hl : l z ∈ space univ)
    (hu : ∀ᵐ x, F x ∈ V → (u.val + l z : Bundle) none x = w (F x))
    (field : Square) (hf : ⇑field =ᵐ[volume.restrict V] w) :
    Transport c k M Y β l z n u V field 0 := by
  intro φ hφ
  obtain ⟨t,hk',he',ht,ht'⟩ := compact_test hF ho hV hsub hk he
    (compact_annulus _ _).measurableSet φ hφ
  refine ⟨t,hk',he',?_⟩
  let v : H univ := ⟨u.val + l z,(space univ).add_mem (full u).property hl⟩
  have hs : HasCompactSupport ⇑φ := hV.isCompact_closure.of_isClosed_subset
    (isClosed_tsupport _) (hφ.trans subset_closure)
  have hw : ∀ᵐ x, F x ∈ V → restrictValue univ v x = field (F x) := by
    filter_upwards [pull_ae hi ((ae_restrict_iff' op.measurableSet).mp hf),hu] with x hh hx
    exact fun h => (hx h).trans (hh h).symm
  rw [hz] at hg
  have H := physical_energy hF hi ha hg.det hg.unit v φ hs hφ t ht' field hw
  have B := flat_mass hF ha hg.det n (Y z) β v φ hφ t ht field hw
  rw [form_apply,hz]
  change energy (M z) v t + ⟪volumePart (M z) (strength n) 0 (Y z) β
    (restrictValue univ v),restrictValue Ω t⟫ = _
  rw [H,B,inner_zero_left]
  abel

end Rotating.Energy.Coordinates
#print axioms Rotating.Energy.Coordinates.flat_transport
