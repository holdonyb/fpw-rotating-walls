import OpenTrace
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
namespace Rotating.Circle
open Set Filter Topology FPW
open scoped InnerProductSpace Real
set_option maxHeartbeats 1300000

private theorem second_nonpos {f g : ℝ → ℝ} {a d : ℝ} (hm : IsLocalMax f a)
    (h : ∀ᶠ x in 𝓝 a, HasDerivAt f (g x) x) (hg : HasDerivAt g d a) : d ≤ 0 := by
  by_contra! hd
  have hz := hm.hasDerivAt_eq_zero h.self_of_nhds
  have he : ∀ᶠ x in 𝓝 a, a < x → 0 < g x := by
    have he' := (hasDerivAt_iff_tendsto_slope.mp hg).eventually (lt_mem_nhds hd)
    rw [eventually_nhdsWithin_iff] at he'
    filter_upwards [he'] with x hx ha
    have hh := hx (by exact ha.ne')
    rw [slope_def_field,hz,sub_zero] at hh
    simpa only [zero_mul] using (lt_div_iff₀ (sub_pos.mpr ha)).mp hh
  obtain ⟨l,r,ha,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (h.and he)
  obtain ⟨b,hb,hb'⟩ := ((show ∀ᶠ x in 𝓝 a, f x ≤ f a from hm).and
    (isOpen_Ioo.mem_nhds ha)).exists_gt
  have ht : Icc a b ⊆ Ioo l r := fun _ hx =>
    ⟨ha.1.trans_le hx.1,hx.2.trans_lt hb'.2.2⟩
  obtain ⟨c,hc,eq⟩ := exists_hasDerivAt_eq_slope f g hb
    (fun _ hx => (hsub (ht hx)).1.continuousAt.continuousWithinAt)
    (fun _ hx => (hsub (ht (Ioo_subset_Icc_self hx))).1)
  have hp := (hsub (ht (Ioo_subset_Icc_self hc))).2 hc.1
  exact hp.not_ge (eq.trans_le (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hb'.1) (sub_pos.mpr hb).le))

/-- Scalar projection on the value at a complex maximum suffices.
The mode may have no derivative at either endpoint. -/
theorem ode_maximum {u v : ℝ → ℂ} {a c : ℝ} {b : ℂ}
    (hm : IsLocalMax (fun t => ‖u t‖) a)
    (h : ∀ᶠ x in 𝓝 a, HasDerivAt u (v x) x)
    (hg : HasDerivAt v (c • u a - b) a) : c * ‖u a‖ ≤ ‖b‖ := by
  by_cases hz : u a = 0
  · simp [hz]
  let z := u a
  have hm' : IsLocalMax (fun t => ⟪u t,z⟫_ℝ) a := by
    filter_upwards [show ∀ᶠ t in 𝓝 a, ‖u t‖ ≤ ‖u a‖ from hm] with t ht
    change ⟪u t,z⟫_ℝ ≤ ⟪z,z⟫_ℝ
    rw [real_inner_self_eq_norm_mul_norm]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
  have h' : ∀ᶠ x in 𝓝 a, HasDerivAt (fun t => ⟪u t,z⟫_ℝ) ⟪v x,z⟫_ℝ x := by
    filter_upwards [h] with x hx
    simpa only [inner_zero_right,zero_add] using hx.inner ℝ (hasDerivAt_const x z)
  have h'' : HasDerivAt (fun t => ⟪v t,z⟫_ℝ) ⟪c • z - b,z⟫_ℝ a := by
    simpa only [inner_zero_right,zero_add] using hg.inner ℝ (hasDerivAt_const a z)
  have hle := second_nonpos (g := fun t => ⟪v t,z⟫_ℝ) hm' h' h''
  rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_mul_norm,
    ← mul_assoc,sub_nonpos] at hle
  exact le_of_mul_le_mul_right (hle.trans (real_inner_le_norm b z)) (norm_pos_iff.mpr hz)

theorem ode_bound {u v B : ℝ → ℂ} {L c M : ℝ} (hl : 0 < L)
    (hc : Continuous u) (hz : u 0 = 0) (hp : 0 ≤ c)
    (hend : c * ‖u L‖ ≤ M)
    (hd : ∀ x ∈ Ioo 0 L, HasDerivAt u (v x) x)
    (hdd : ∀ x ∈ Ioo 0 L, HasDerivAt v (c • u x - B x) x)
    (hb : ∀ x ∈ Ioo 0 L, ‖B x‖ ≤ M) :
    ∀ x ∈ Icc 0 L, c * ‖u x‖ ≤ M := by
  obtain ⟨a,ha,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hl.le)
    hc.norm.continuousOn
  intro x hx
  refine (mul_le_mul_of_nonneg_left (hmax hx) hp).trans ?_
  change c * ‖u a‖ ≤ M
  rcases ha.1.eq_or_lt with h|h
  · rw [← h,hz,norm_zero,mul_zero]
    exact (mul_nonneg hp (norm_nonneg _)).trans hend
  rcases ha.2.eq_or_lt with h'|h'
  · rwa [h']
  have hi : a ∈ Ioo 0 L := ⟨h,h'⟩
  have hm : IsLocalMax (fun t => ‖u t‖) a :=
    hmax.isLocalMax (Icc_mem_nhds h h')
  exact (ode_maximum hm (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hi) hd) (hdd a hi)).trans (hb a hi)

end Rotating.Circle
#print axioms Rotating.Circle.ode_bound
