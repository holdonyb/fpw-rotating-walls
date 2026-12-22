import ModeMaximum
import TraceMultiplier

noncomputable section
namespace Rotating.Circle
open Set Filter Topology MeasureTheory FPW FPW.StripPacked TraceReader
open scoped Real
set_option maxHeartbeats 1700000

variable {U V Ux Uxx Ut Utt : Function2} {L x : ℝ}
structure OpenCylinder (L : ℝ) (V : Function2)
    (U Ux Uxx Ut Utt : Function2) : Prop where
  cont : ContinuousOn (Function.uncurry U) (region (2*L))
  cont_x : ContinuousOn (Function.uncurry Ux) (region (2*L))
  cont_xx : ContinuousOn (Function.uncurry Uxx) (region (2*L))
  cont_t : ContinuousOn (Function.uncurry Ut) (region (2*L))
  cont_tt : ContinuousOn (Function.uncurry Utt) (region (2*L))
  deriv_x : ∀ x ∈ Ioo 0 (2*L), ∀ t, HasDerivAt (fun y => U y t) (Ux x t) x
  deriv_xx : ∀ x ∈ Ioo 0 (2*L), ∀ t, HasDerivAt (fun y => Ux y t) (Uxx x t) x
  deriv_t : ∀ x ∈ Ioo 0 (2*L), ∀ t, HasDerivAt (U x) (Ut x t) t
  deriv_tt : ∀ x ∈ Ioo 0 (2*L), ∀ t, HasDerivAt (Ut x) (Utt x t) t
  period : ∀ x ∈ Ioo 0 (2*L), Function.Periodic (U x) (2*π)

  equation : ∀ x ∈ Ioo 0 (2*L), ∀ t, Uxx x t + Utt x t + V x t * U x t = 0

private theorem open_angular_period {f h : ℝ → ℂ}
    (hp : Function.Periodic f (2*π)) (hd : ∀ t, HasDerivAt f (h t) t) :
    h (2*π) = h 0 := by
  have hx : HasDerivAt (fun t => f (t + 2*π)) (h (2*π)) (0:ℝ) := by
    simpa only [Function.comp_def, zero_add, one_smul] using
      (hd (0 + 2*π)).scomp (0:ℝ) ((hasDerivAt_id' (0:ℝ)).add_const (2*π))
  have he : (fun t => f (t + 2*π)) = f := funext hp
  rw [he] at hx
  exact hx.unique (hd 0)

theorem OpenCylinder.angular_mean (h : OpenCylinder L V U Ux Uxx Ut Utt)
    (hx : x ∈ Ioo 0 (2*L)) (n : ℤ) :
    mean n (Utt x) = -(stripFreq n ^ 2 • mode U n x) := by
  have hp := h.period x hx
  have h₁ := mean_deriv n (h.deriv_t x hx) (continuous_slice h.cont_t hx) hp.eq
  have h₂ := mean_deriv n (h.deriv_tt x hx) (continuous_slice h.cont_tt hx)
    (open_angular_period hp (h.deriv_t x hx))
  rw [h₂, h₁, mode, stripFreq_eq, sq_abs, Complex.real_smul, Complex.ofReal_pow,
    Complex.ofReal_intCast]
  linear_combination ((n : ℂ)^2 * mean n (U x)) * Complex.I_sq



variable {v : ℝ → StripEndpoint}

theorem OpenCylinder.ode (h : OpenCylinder L V U Ux Uxx Ut Utt)
    (hx : x ∈ Ioo 0 (2*L)) (n : ℤ) :
    HasDerivAt (mode Ux n)
      (stripFreq n ^ 2 • mode U n x - mean n (fun t => V x t * U x t)) x := by
  refine (mode_deriv n hx h.cont_x h.cont_xx h.deriv_xx).congr_deriv ?_
  have he : (fun t => V x t * U x t) = fun t => (-1 : ℂ) * (Uxx x t + Utt x t) := by
    funext t
    linear_combination h.equation x hx t
  rw [he,mean_mul,mean_add _ (continuous_slice h.cont_xx hx) (continuous_slice h.cont_tt hx),
    h.angular_mean hx n,neg_one_mul]
  unfold mode
  abel

theorem OpenCylinder.decay (h : OpenCylinder L V U Ux Uxx Ut Utt)
    (hl : 0 < L)
    (hV : ContinuousOn (Function.uncurry V) (closedRegion (2*L)))
    (hper : ∀ x ∈ Ioo 0 (2*L), Function.Periodic (V x) (2*π))
    (hc : Continuous v) (hz : v 0 = 0)
    (he : ∀ x ∈ Ioo 0 (2*L), ∀ j, v x j = mode U j x) :
    ∃ M : ℝ, ∀ j : ℤ, ∀ x ∈ Icc 0 L, (1 + (j:ℝ)^2) * ‖v x j‖ ≤ M := by
  obtain ⟨A,hA⟩ := (isCompact_Icc (a := (0:ℝ)) (b := L)).exists_bound_of_continuousOn
    hc.continuousOn
  obtain ⟨B,hB⟩ := rectangle_bound isCompact_Icc hV
  have hi : L ∈ Ioo 0 (2*L) := ⟨hl,by linarith⟩
  have hb : 0 ≤ B := (norm_nonneg _).trans
    (hB L (Ioo_subset_Icc_self hi) 0 (left_mem_Icc.mpr (by positivity)))
  obtain ⟨C,hC⟩ := mode_bounded (isCompact_singleton (x := L))
    (h.cont_tt.mono (Set.prod_mono (singleton_subset_iff.mpr hi) (Subset.refl _)))
  refine ⟨A + max C (B*A),fun j => ?_⟩
  let u := fun y => v y j
  let E := lp.evalCLM ℝ (fun _ : ℤ => ℂ) 2 j
  have hu : Continuous u := E.continuous.comp hc
  have hi' : Ioo 0 L ⊆ Ioo 0 (2*L) := Ioo_subset_Ioo_right hi.2.le
  have huL : stripFreq j ^ 2 * ‖u L‖ ≤ max C (B*A) := by
    have h' := hC j L (mem_singleton L)
    rw [mode,h.angular_mean hi j,norm_neg,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg _),← he _ hi] at h'
    exact h'.trans (le_max_left _ _)
  let F := fun y => mean j (fun t => V y t * U y t)
  have hf (y) (hy : y ∈ Ioo 0 L) : ‖F y‖ ≤ max C (B*A) := by
    have hy' := hi' hy
    have hy'' := Ioo_subset_Icc_self hy'
    have hp := product_bound (continuous_slice h.cont hy') (h.period y hy')
      (continuous_slice hV hy'') (hper y hy') (he y hy') (hB y hy'') j
    exact (hp.trans (mul_le_mul_of_nonneg_left (hA y (Ioo_subset_Icc_self hy)) hb)).trans
      (le_max_right _ _)
  have hd (y) (hy : y ∈ Ioo 0 L) : HasDerivAt u (mode Ux j y) y := by
    apply (mode_deriv j (hi' hy) h.cont h.cont_x h.deriv_x).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds (hi' hy)] with z h'
    exact he z h' j
  have hdd (y) (hy : y ∈ Ioo 0 L) :
      HasDerivAt (mode Ux j) (stripFreq j ^ 2 • u y - F y) y := by
    unfold u
    rw [he y (hi' hy) j]
    exact h.ode (hi' hy) j
  have hu0 : u 0 = 0 := by simp [u,hz]
  intro y hy
  have hb' := ode_bound hl hu hu0 (sq_nonneg _) huL hd hdd hf y hy
  rw [stripFreq_eq,sq_abs] at hb'
  rw [add_mul,one_mul]
  exact add_le_add ((lp.norm_apply_le_norm (by norm_num) (v y) j).trans (hA y hy)) hb'

end Rotating.Circle
#print axioms Rotating.Circle.OpenCylinder.decay
