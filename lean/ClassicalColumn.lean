import CircleTrace

/-! Real-coefficient strip. The rectangular differentiation and
periodicity lemmas are adapted from FPW.WallModes and FPW.WallModesODE
at ecb4057. No radial or zero-potential assumption is used. -/
noncomputable section
namespace Rotating.Circle
open Set Filter Topology MeasureTheory FPW FPW.StripPacked
open scoped Real ComplexConjugate

abbrev Function2 := ℝ → ℝ → ℂ

def region (T : ℝ) : Set (ℝ × ℝ) := Ioo 0 T ×ˢ univ
def closedRegion (T : ℝ) : Set (ℝ × ℝ) := Icc 0 T ×ˢ univ

def mode (U : Function2) (n : ℤ) (x : ℝ) : ℂ := mean n (U x)
variable {U V Ux Uxx Ut Utt : Function2} {T L x : ℝ} {s K : ℕ}
theorem continuous_slice {S : Set ℝ}
    (h : ContinuousOn (Function.uncurry U) (S ×ˢ univ)) (hx : x ∈ S) :
    Continuous (U x) :=
  h.comp_continuous (f := fun t => (x,t)) (by fun_prop) (fun _ => ⟨hx, trivial⟩)

theorem continuous_column {S : Set ℝ}
    (h : ContinuousOn (Function.uncurry U) (S ×ˢ univ)) (t : ℝ) :
    ContinuousOn (fun y => U y t) S :=
  h.comp (f := fun y => (y,t)) (by fun_prop) (fun _ hy => ⟨hy, trivial⟩)

theorem rectangle_bound {S : Set ℝ} (hc : IsCompact S)
    (h : ContinuousOn (Function.uncurry U) (S ×ˢ univ)) :
    ∃ B : ℝ, ∀ x ∈ S, ∀ t ∈ Icc 0 (2*π), ‖U x t‖ ≤ B := by
  obtain ⟨B,hB⟩ := (hc.prod (isCompact_Icc (a := (0 : ℝ)) (b := 2*π))).exists_bound_of_continuousOn
    (h.mono (Set.prod_mono (Set.Subset.refl _) (Set.subset_univ _)))
  exact ⟨B, fun x hx t ht => hB (x,t) ⟨hx,ht⟩⟩

theorem mode_bounded {S : Set ℝ} (hc : IsCompact S)
    (h : ContinuousOn (Function.uncurry U) (S ×ˢ univ)) :
    ∃ B : ℝ, ∀ n, ∀ x ∈ S, ‖mode U n x‖ ≤ B := by
  obtain ⟨B,hB⟩ := rectangle_bound hc h
  refine ⟨B, fun n x hx => ?_⟩
  have hb : ∀ t ∈ uIoc 0 (2*π), ‖weight n t * U x t‖ ≤ B := by
    intro t ht
    rw [norm_mul, norm_weight, one_mul]
    exact hB x hx t (period_inclusion ht)
  rw [mode, mean, norm_div, Complex.norm_real, Real.norm_eq_abs,
    div_le_iff₀ (by positivity : (0 : ℝ) < |2*π|)]
  simpa only [sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const hb

theorem mode_continuous {S : Set ℝ} (hc : IsCompact S)
    (h : ContinuousOn (Function.uncurry U) (S ×ˢ univ)) (n : ℤ) :
    ContinuousOn (mode U n) S := by
  obtain ⟨B,hB⟩ := rectangle_bound hc h
  unfold mode mean
  simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2*π)]
  apply ContinuousOn.div_const
  refine MeasureTheory.continuousOn_of_dominated (F := fun x t => weight n t * U x t)
    (bound := fun _ => B) ?_ ?_ (integrable_const _) ?_
  · exact fun _ hx => ((continuous_weight n).mul (continuous_slice h hx)).aestronglyMeasurable
  · intro x hx
    refine ae_restrict_of_forall_mem measurableSet_Ioc ?_
    intro t ht
    rw [norm_mul, norm_weight, one_mul]
    exact hB x hx t (Ioc_subset_Icc_self ht)
  · exact .of_forall fun t => continuousOn_const.mul (continuous_column h t)

/-- Differentiation has no endpoint hypothesis. All domination comes from
a compact rectangle strictly within the open cylinder. -/
theorem mode_deriv (n : ℤ) (hx : x ∈ Ioo 0 T)
    (hU : ContinuousOn (Function.uncurry U) (region T))
    (hV : ContinuousOn (Function.uncurry V) (region T))
    (hd : ∀ y ∈ Ioo 0 T, ∀ t, HasDerivAt (fun r => U r t) (V y t) y) :
    HasDerivAt (mode U n) (mode V n x) x := by
  obtain ⟨c, hc, hcx⟩ := exists_between hx.1
  obtain ⟨b, hxb, hb⟩ := exists_between hx.2
  have hsub : Icc c b ⊆ Ioo 0 T := fun _ hy => ⟨hc.trans_le hy.1, hy.2.trans_lt hb⟩
  have hn := Icc_mem_nhds hcx hxb
  obtain ⟨B,hB⟩ := rectangle_bound isCompact_Icc
    (hV.mono (Set.prod_mono hsub (Set.Subset.refl univ)))
  have hcU {y : ℝ} (hy : y ∈ Ioo 0 T) : Continuous (fun t => weight n t * U y t) :=
    (continuous_weight n).mul (continuous_slice hU hy)
  have hcV : Continuous (fun t => weight n t * V x t) :=
    (continuous_weight n).mul (continuous_slice hV hx)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y t => weight n t * U y t) (F' := fun y t => weight n t * V y t)
    (bound := fun _ => B) (a := 0) (b := 2*π) (μ := volume) hn ?_
    ((hcU hx).intervalIntegrable _ _) hcV.aestronglyMeasurable ?_
    (continuous_const.intervalIntegrable _ _) ?_).2.div_const ((2*π : ℝ) : ℂ)
  · filter_upwards [hn] with y hy
    exact (hcU (hsub hy)).aestronglyMeasurable
  · exact .of_forall fun t ht y hy => by
      rw [norm_mul, norm_weight, one_mul]
      exact hB y hy t (period_inclusion ht)
  · exact .of_forall fun t _ y hy => (hd y (hsub hy) t).const_mul (weight n t)

structure Cylinder (L : ℝ) (V : Function2)
    (U Ux Uxx Ut Utt : Function2) : Prop where
  cont : ContinuousOn (Function.uncurry U) (closedRegion (2*L))
  cont_x : ContinuousOn (Function.uncurry Ux) (region (2*L))
  cont_xx : ContinuousOn (Function.uncurry Uxx) (region (2*L))
  cont_t : ContinuousOn (Function.uncurry Ut) (region (2*L))
  cont_tt : ContinuousOn (Function.uncurry Utt) (region (2*L))
  deriv_x : ∀ x ∈ Ioo 0 (2*L), ∀ t, HasDerivAt (fun y => U y t) (Ux x t) x
  deriv_xx : ∀ x ∈ Ioo 0 (2*L), ∀ t, HasDerivAt (fun y => Ux y t) (Uxx x t) x
  deriv_t : ∀ x ∈ Ioo 0 (2*L), ∀ t, HasDerivAt (U x) (Ut x t) t
  deriv_tt : ∀ x ∈ Ioo 0 (2*L), ∀ t, HasDerivAt (Ut x) (Utt x t) t
  period : ∀ x ∈ Icc 0 (2*L), Function.Periodic (U x) (2*π)

  equation : ∀ x ∈ Ioo 0 (2*L), ∀ t, Uxx x t + Utt x t + V x t * U x t = 0

private theorem angular_period {f h : ℝ → ℂ}
    (hp : Function.Periodic f (2*π)) (hd : ∀ t, HasDerivAt f (h t) t) :
    h (2*π) = h 0 := by
  have hx : HasDerivAt (fun t => f (t + 2*π)) (h (2*π)) (0:ℝ) := by
    simpa only [Function.comp_def, zero_add, one_smul] using
      (hd (0 + 2*π)).scomp (0:ℝ) ((hasDerivAt_id' (0:ℝ)).add_const (2*π))
  have he : (fun t => f (t + 2*π)) = f := funext hp
  rw [he] at hx
  exact hx.unique (hd 0)

theorem Cylinder.angular_mean (h : Cylinder L V U Ux Uxx Ut Utt)
    (hx : x ∈ Ioo 0 (2*L)) (n : ℤ) :
    mean n (Utt x) = -(stripFreq n ^ 2 • mode U n x) := by
  have hp := h.period x (Ioo_subset_Icc_self hx)
  have h₁ := mean_deriv n (h.deriv_t x hx) (continuous_slice h.cont_t hx) hp.eq
  have h₂ := mean_deriv n (h.deriv_tt x hx) (continuous_slice h.cont_tt hx)
    (angular_period hp (h.deriv_t x hx))
  rw [h₂, h₁, mode, stripFreq_eq, sq_abs, Complex.real_smul, Complex.ofReal_pow,
    Complex.ofReal_intCast]
  linear_combination ((n : ℂ)^2 * mean n (U x)) * Complex.I_sq


variable {hL : 0 < L} {hs : 1 ≤ s} {C low : StripPacked (2*L)} {Z : StripEndpoint}

def Represents (s : ℕ) (C : StripPacked (2*L)) (V : Function2) : Prop :=
  ∀ x ∈ Ioo 0 (2*L), Summable (fun i => ‖raw s C i x‖) ∧
    ∀ t, HasSum (fun i => raw s C i x * wallPhase t ^ i) (V x t)

theorem Cylinder.radial_ode (h : Cylinder L V U Ux Uxx Ut Utt)
    (hv : Represents s C V) (hx : x ∈ Ioo 0 (2*L)) (n : ℤ) :
    HasDerivAt (mode Ux n)
      (stripFreq n ^ 2 • mode U n x - stripAngularProduct (raw s C) (mode U) n x) x := by
  refine (mode_deriv n hx h.cont_x h.cont_xx h.deriv_xx).congr_deriv ?_
  have hp := convolution_mean n (hv x hx).1 (hv x hx).2
    (continuous_slice h.cont (Ioo_subset_Icc_self hx))
  have he : (fun t => V x t * U x t) = fun t => (-1 : ℂ) * (Uxx x t + Utt x t) := by
    funext t
    linear_combination h.equation x hx t
  rw [he,mean_mul,mean_add _ (continuous_slice h.cont_xx hx) (continuous_slice h.cont_tt hx),
    h.angular_mean hx n] at hp
  rw [stripAngularProduct,show (fun j => raw s C j x * mode U (n-j) x) =
    (fun j => raw s C j x * mean (n-j) (U x)) from rfl,← hp,mode,neg_one_mul]
  abel

def Cylinder.column (h : Cylinder L V U Ux Uxx Ut Utt) (hv : Represents s C V)
    (ha : Admissible (by linarith : 0 < 2*L) hs K C)
    (hr : ∀ n x, x ∈ Icc 0 (2*L) → raw s C (-n) x = conj (raw s C n x))
    (hl : ∀ n, EqOn (raw (s+1) low n) (stripLower K (mode U) n) (Icc 0 (2*L)))
    (hz : endpoint (s+1) Z = fun j => mode U j (2*L))
    (hzero : ∀ t, U 0 t = 0) : Column hL hs K := by
  have hsub : region (2*L) ⊆ closedRegion (2*L) :=
    Set.prod_mono Ioo_subset_Icc_self (Set.Subset.refl _)
  refine ⟨C,low,Z,mode U,mode Ux,ha,hr,mode_bounded isCompact_Icc h.cont,
    mode_continuous isCompact_Icc h.cont,hl,hz,fun n => ?_,
    fun n _ hx => mode_deriv n hx (h.cont.mono hsub) h.cont_x h.deriv_x,
    fun n _ hx => h.radial_ode hv hx n⟩
  simp [mode,mean,hzero]

end Rotating.Circle
#print axioms Rotating.Circle.Cylinder.column
