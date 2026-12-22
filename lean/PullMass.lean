import PullClosure
noncomputable section
namespace Rotating.Energy.Coordinates
open Set MeasureTheory Filter Topology Metric Pull Meridian Mask
open scoped RealInnerProductSpace
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096
variable {Ω V : Set Plane} {F : Plane ≃ₜ Plane} {D : MatrixField}

theorem pull_ae (hi : ContDiff ℝ 1 F.symm) {p : Plane → Prop}
    (h : ∀ᵐ y, p y) : ∀ᵐ x, p (F x) := by
  rw [ae_iff] at h ⊢
  have hs : {x | ¬ p (F x)} = F.symm '' {y | ¬ p y} := by
    ext x
    constructor
    · exact fun hx => ⟨F x,hx,F.symm_apply_apply x⟩
    rintro ⟨y,hy,rfl⟩
    simpa using hy
  rw [hs]
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (hi.differentiable (by simp)).differentiableOn h

theorem scaled_force (n : ℕ) {R : ℝ} (hr : 0 < R) (w : Wave 2) (x : Plane)
    (hx : 0 < R+x 1) :
    (strength n * R⁻¹ * R⁻¹ * ((1:ℝ)*(1+R⁻¹*x 1)⁻¹*(1+R⁻¹*x 1)⁻¹)-1) • w x =
      force n R w x - w x := by
  have hs : 1+R⁻¹*x 1 = (R+x 1)/R := by field_simp
  rw [hs,inv_div,Complex.real_smul,force,strength]
  push_cast
  have hz := Complex.ofReal_ne_zero.mpr hr.ne'
  have hz' := Complex.ofReal_ne_zero.mpr hx.ne'
  push_cast at hz'
  field_simp

theorem mass_action (D : MatrixField) (γ τ : ℝ) (y β : Coef)
    (hy : ∀ᵐ x, 0 < 1 + τ*y x) (hv : IsUnit (1 + τ • multiply y)) :
    Acts (volumePart D γ τ y β) (massAt D γ τ y β) := by
  have ha := identity_action.add (scalar_action (D 0 0))
  have hd := identity_action.add (scalar_action (D 1 1))
  have hb := scalar_action (D 0 1)
  have hc := scalar_action (D 1 0)
  exact (jac_acts ha hb hc hd).mul
    (potential_acts (scalar_action y) (scalar_action β) γ τ hv
      (hy.mono fun _ hh => hh.ne'))

theorem physical_mass (hF : ContDiff ℝ 1 F) (ha : Aligned F D)
    (hp : ∀ᵐ x, 0 < detAt D x) (n : ℕ) {R : ℝ} (hr : 0 < R) (y β : Coef)
    (hy : ∀ᵐ x, 0 < 1 + R⁻¹*y x) (hv : IsUnit (1 + R⁻¹ • multiply y))
    (hV : MeasurableSet V) (pos : ∀ x ∈ V, 0 < R+x 1)
    (hb : ∀ᵐ x, F x ∈ V → y x = F x 1 ∧ β x = 1)
    (u : H univ) (φ : Smooth) (hφ : tsupport ⇑φ ⊆ V) (t : H Ω)
    (ht : ⇑(restrictValue Ω t) =ᵐ[volume] (⇑φ ∘ F))
    (w : Wave 2) (hu : ∀ᵐ x, F x ∈ V → restrictValue univ u x = w (F x))
    (field pot : Square) (hf : ⇑field =ᵐ[volume.restrict V] w)
    (hq : ⇑pot =ᵐ[volume.restrict V] force n R w) :
    ⟪volumePart D (strength n) R⁻¹ y β (restrictValue univ u),restrictValue Ω t⟫ =
      ⟪pot - field,value φ⟫ := by
  have he : ⟪pot - field,value φ⟫ = ∫ x, ⟪force n R w x - w x,φ x⟫ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub pot field,value_ae φ,(ae_restrict_iff' hV).mp hf,
      (ae_restrict_iff' hV).mp hq] with x hx hx' hf' hq'
    rw [hx,hx',Pi.sub_apply]
    by_cases h : x ∈ V
    · rw [hf' h,hq' h]
    rw [image_eq_zero_of_notMem_tsupport (mt (@hφ x) h),inner_zero_right,inner_zero_right]
  rw [he,change hF (fun x => ⟪force n R w x - w x,φ x⟫),
    (mass_action D (strength n) R⁻¹ y β hy hv).pair]
  apply integral_congr_ae
  filter_upwards [abs_det ha hp,hu,ht,hb] with x hx hx' ht' hb'
  rw [ht',Function.comp_apply]
  by_cases h : F x ∈ V
  · rw [massAt,hx,hx' h,(hb' h).1,(hb' h).2,mul_smul,scaled_force n hr w _ (pos _ h),
      real_inner_smul_left]
  rw [image_eq_zero_of_notMem_tsupport (mt (@hφ (F x)) h),inner_zero_right,inner_zero_right,mul_zero]

end Rotating.Energy.Coordinates
#print axioms Rotating.Energy.Coordinates.physical_mass
