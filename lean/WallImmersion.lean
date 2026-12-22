import WallBranch
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
namespace Rotating.Orbits
open FPW FPW.ModeBanach Set

private theorem unit_phase (t : ℝ) : ‖wallPhase t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I t

private theorem phase_gap (t u : ℝ) : ‖wallPhase t - wallPhase u‖ ≤ ‖t-u‖ := by
  have e : (Complex.exp (Complex.I * ↑(t-u)) - 1) * wallPhase u =
      wallPhase t - wallPhase u := by
    unfold wallPhase
    rw [sub_mul,one_mul,← Complex.exp_add,Complex.ofReal_sub]
    ring_nf
  rw [← e,norm_mul,unit_phase,mul_one]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

def Regular (w : ℝ → ℂ) : Prop :=
  AnalyticOnNhd ℝ w univ ∧ (∀ t, deriv w t ≠ 0) ∧
    (∀ t, w t ≠ 0) ∧ ∀ t u, w t = w u → wallPhase t = wallPhase u

theorem immersion {g : Space} {L σ a : ℝ} {s : ℕ}
    (hx : σ ∈ Icc 0 (2*L)) (hs : 3 ≤ s) (ha : 0 < a)
    (small : 2 * traceBound s * ‖g‖ < 1)
    (orbit : AnalyticAt ℝ (fun t => rotate t g) 0) :
    Regular (recoveredWall a (ev L σ s) g) := by
  let f := fun t => ev L σ s t g
  have hf (t : ℝ) : AnalyticAt ℝ f t :=
    wallTrace_analyticAt (rot := rotate) (g := g) (ev L σ s)
      (fun α θ => ev_shift hx hs α θ g) orbit t
  have h0 := mul_nonneg (traceBound_pos s).le (norm_nonneg g)
  have hl (t : ℝ) : traceBound s * ‖g‖ < ‖1 + f t‖ := by
    have hb : ‖f t‖ ≤ traceBound s * ‖g‖ := ev_bound hx hs t g
    have he := norm_sub_le (1 + f t) (f t)
    rw [add_sub_cancel_right,norm_one] at he
    linarith
  have ha' : (a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hp (t : ℝ) : wallPhase t ≠ 0 := Complex.exp_ne_zero _
  refine ⟨fun t _ => ((analyticAt_const (v := (a:ℂ))).mul (wallPhase_analyticAt t)).mul
    ((analyticAt_const (v := (1:ℂ))).add (hf t)),?_,?_,?_⟩
  · intro t
    have hd : ‖deriv f t‖ ≤ traceBound s * ‖g‖ :=
      norm_deriv_le_of_lip' h0 (Filter.Eventually.of_forall fun u =>
        (ev_lipschitz hx hs u t g).trans (mul_le_mul_of_nonneg_left (phase_gap u t) h0))
    have he : Complex.I * (1 + f t) + deriv f t ≠ 0 := by
      intro e
      have hn := congrArg norm (eq_neg_of_add_eq_zero_left e)
      rw [norm_mul,Complex.norm_I,one_mul,norm_neg] at hn
      exact (hd.trans_lt (hl t)).ne hn.symm
    have hw : HasDerivAt wallPhase (wallPhase t * Complex.I) t := by
      simpa [wallPhase] using! (((hasDerivAt_id' t).ofReal_comp.mul_const Complex.I).cexp)
    have h := (hw.const_mul (a:ℂ)).mul
      ((hf t).differentiableAt.hasDerivAt.const_add (1:ℂ))
    have eq : deriv (recoveredWall a (ev L σ s) g) t =
        ↑a * wallPhase t * (Complex.I * (1 + f t) + deriv f t) := by
      refine h.deriv.trans ?_
      ring
    rw [eq]
    exact mul_ne_zero (mul_ne_zero ha' (hp t)) he
  · intro t
    exact mul_ne_zero (mul_ne_zero ha' (hp t)) (norm_pos_iff.mp (h0.trans_lt (hl t)))
  · intro t u eq
    have e : wallPhase t * (1+f t) = wallPhase u * (1+f u) := by
      apply mul_left_cancel₀ ha'
      rw [← mul_assoc,← mul_assoc]
      exact eq
    have e' : (wallPhase t - wallPhase u) * (1+f t) = wallPhase u * (f u-f t) := by
      rw [sub_mul,e]
      ring
    by_contra h
    have he := congrArg norm e'
    rw [norm_mul,norm_mul,unit_phase,one_mul,norm_sub_rev (f u),mul_comm] at he
    exact (mul_lt_mul_of_pos_right (hl t) (norm_sub_pos_iff.mpr h)).not_ge
      (he.trans_le (ev_lipschitz hx hs t u g))

end Rotating.Orbits
#print axioms Rotating.Orbits.immersion
