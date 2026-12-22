import CutLocal

noncomputable section
namespace Rotating
open Filter Topology Set MeasureTheory

variable {n : ℕ} {α β w : Wave n} {D : Set (Point n)}

/-- Two separated cutoffs. β is one minus the outer cutoff. The auxiliary
field need only be defined with regularity near the support of β.
The only differential equation required of it is the inner equation. -/
theorem two_cutoffs (hn : 2 ≤ n) {d : Point n} (hd : ‖d‖ = 1)
    (hα : ContDiff ℝ 2 α) (hβ : ContDiff ℝ 4 β)
    (ha : HasCompactSupport α) (hb : HasCompactSupport β)
    (sep : ∀ x, (β =ᶠ[𝓝 x] fun _ => 1) ∨ (α =ᶠ[𝓝 x] fun _ => 0))
    (rim : ∀ x ∈ frontier D, α x = 1 ∧ β x = 1 ∧ plane d x + w x = 0)
    (hw : ∀ x ∈ Dᶜ, x ∈ tsupport β → ContinuousWithinAt w Dᶜ x)
    (h2 : ∀ x ∈ (closure D)ᶜ, x ∈ tsupport β → ContDiffAt ℝ 2 w x)
    (h3 : ∀ x, (∃ c : ℂ, β =ᶠ[𝓝 x] fun _ => c) ∨ ContDiffAt ℝ 3 w x)
    (eq : ∀ x ∈ (closure D)ᶜ, x ∈ tsupport β →
      lap w x + w x = -cutSource α (freeField (-cutSource β w)) x) :
    let f := -cutSource β w
    let z := freeField f
    solves 1 d D (β*w - α*z + z) (sourceFar volume f (greenAmp n)) := by
  intro f z
  obtain ⟨hf,hfc⟩ := regular_source hβ hb h3
  obtain ⟨hz,hze,_⟩ := true_free_inverse hn hf hfc
  have hz' : ContDiff ℝ 2 z := hz
  have hβ' : ContDiff ℝ 2 β := hβ.of_le (by norm_num)
  have ho {x : Point n} (h : x ∉ tsupport β) : β*w =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [zero_away h] with y hy
    simp [hy]
  have hbc : ContinuousOn (β*w) Dᶜ := by
    intro x hx
    by_cases h : x ∈ tsupport β
    · exact hβ.continuous.continuousWithinAt.mul (hw x hx h)
    · exact (continuousAt_const.congr (ho h).symm).continuousWithinAt
  have hbd (x) (hx : x ∈ (closure D)ᶜ) : ContDiffAt ℝ 2 (β*w) x := by
    by_cases h : x ∈ tsupport β
    · exact hβ'.contDiffAt.mul (h2 x hx h)
    · exact contDiffAt_const.congr_of_eventuallyEq (ho h)
  have he (x) (hx : x ∈ (closure D)ᶜ) :
      lap (β*w) x + (β*w) x = f x - β x * cutSource α z x := by
    by_cases h : x ∈ tsupport β
    · rw [lap_prod_at hβ'.contDiffAt (h2 x hx h),Pi.mul_apply]
      have heq : lap w x + w x = -cutSource α z x := eq x hx h
      change _ = -cutSource β w x - _
      linear_combination β x * heq
    · have hlo : lap (β*w) x = 0 := by
        have hv : fderiv ℝ (β*w) =ᶠ[𝓝 x] fun _ => 0 := by
          filter_upwards [(ho h).eventuallyEq_nhds] with y hy
          simp [hy.fderiv_eq]
        rw [lap_formula (((hbd x hx).fderiv_right
          (by norm_num : (1 : WithTop ℕ∞)+1 ≤ 2)).differentiableAt (by simp)),hv.fderiv_eq]
        simp
      simp [hlo,f,local_constant_source (zero_away h),image_eq_zero_of_notMem_tsupport h]
  have e : total 1 d (β*w - α*z) = plane d + (β*w - α*z) := by
    funext x
    simp [total,plane]
  apply physical_splice hn d D hf hfc (hb.mul_right.sub ha.mul_right)
  · rw [e]
    exact (plane_smooth d).continuous.continuousOn.add
      (hbc.sub (hα.mul hz').continuous.continuousOn)
  · intro x hx
    obtain ⟨a,b,c⟩ := rim x hx
    rw [e]
    change plane d x + (β x * w x - α x * z x) + z x = 0
    rw [a,b,one_mul,one_mul,← add_sub_assoc,sub_add_cancel,c]
  · rw [e]
    exact (plane_smooth d).contDiffOn.add
      ((show ContDiffOn ℝ 2 (β*w) (closure D)ᶜ from
        fun x hx => (hbd x hx).contDiffWithinAt).sub (hα.mul hz').contDiffOn)
  · intro x hx
    change lap (total 1 d (β*w - α*z)) x + total 1 d (β*w - α*z) x = f x
    rw [e,lap_add_at (v := β*w - α*z) (plane_smooth d).contDiffAt ((hbd x hx).sub (hα.mul hz').contDiffAt),
      lap_sub_at (v := α*z) (hbd x hx) (hα.mul hz').contDiffAt,lap_prod_at hα.contDiffAt hz'.contDiffAt,
      Pi.add_apply,Pi.sub_apply,Pi.mul_apply α]
    have hF : -lap z x - z x = f x := hze x
    have hcancel : β x * cutSource α z x = cutSource α z x ∧ α x * f x = 0 := by
      rcases sep x with h|h
      · simp [h.self_of_nhds,f,local_constant_source h]
      · simp [h.self_of_nhds,local_constant_source h]
    linear_combination (plane_lap d hd x) + (he x hx) + α x * hF - hcancel.1 + hcancel.2

end Rotating
#print axioms Rotating.two_cutoffs
