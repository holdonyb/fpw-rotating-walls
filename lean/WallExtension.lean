import OpenCylinder

noncomputable section
namespace Rotating.Circle
open Set Filter Topology MeasureTheory FPW FPW.StripPacked TraceReader
open scoped Real
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096

private theorem inv_weight :
    Summable (fun n : ℤ => 1 / (1+(n:ℝ)^2)) := by
  have h : Summable (fun n : ℤ => 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_int_pow.mpr (by norm_num)
  have hd : Summable (fun n : ℤ => if n = 0 then (1 : ℝ) else 0) :=
    (hasSum_ite_eq 0 (1 : ℝ)).summable
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ (h.add hd)
  intro n
  by_cases hn : n = 0
  · simp [hn]
  · have hne : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    simp only [hn, if_false, add_zero]
    exact one_div_le_one_div_of_le (by positivity) (le_add_of_nonneg_left zero_le_one)


variable {U V Ux Uxx Ut Utt : Function2} {L : ℝ}

/-- The value chosen at the initial edge is immaterial in the interior.
When chosen zero it gives the continuous extension on the closed half-band. -/
theorem OpenCylinder.extension (h : OpenCylinder L V U Ux Uxx Ut Utt)
    {v : ℝ → StripEndpoint} (hl : 0 < L)
    (hV : ContinuousOn (Function.uncurry V) (closedRegion (2*L)))
    (hper : ∀ x ∈ Ioo 0 (2*L), Function.Periodic (V x) (2*π))
    (hc : Continuous v) (hz : v 0 = 0)
    (he : ∀ x ∈ Ioo 0 (2*L), ∀ j, v x j = mode U j x)
    (hzero : ∀ t, U 0 t = 0) :
    ContinuousOn (Function.uncurry U) (closedRegion L) := by
  obtain ⟨M,hM⟩ := h.decay hl hV hper hc hz he
  let b := fun j : ℤ => M * (1 / (1+(j:ℝ)^2))
  have hs : Summable b := inv_weight.mul_left M
  have hb (j : ℤ) (x) (hx : x ∈ Icc 0 L) : ‖v x j‖ ≤ b j := by
    unfold b
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),mul_comm]
    exact hM j x hx
  let F := fun (j : ℤ) (z : ℝ × ℝ) => v z.1 j * wallPhase z.2 ^ j
  have hf (j : ℤ) : Continuous (F j) := by
    have h₁ : Continuous (fun z : ℝ × ℝ => v z.1 j) :=
      (lp.evalCLM ℝ (fun _ : ℤ => ℂ) 2 j).continuous.comp (hc.comp continuous_fst)
    have h₂ : Continuous (fun z : ℝ × ℝ => wallPhase z.2) := by unfold wallPhase; fun_prop
    exact h₁.mul (h₂.zpow₀ j (fun _ => Or.inl (Complex.exp_ne_zero _)))
  have hbd (j : ℤ) (z) (hzz : z ∈ closedRegion L) : ‖F j z‖ ≤ b j := by
    unfold F
    rw [norm_mul,norm_zpow,show ‖wallPhase z.2‖ = 1 from Complex.norm_exp_ofReal_mul_I _,
      one_zpow,mul_one]
    exact hb j z.1 hzz.1
  apply (continuousOn_tsum (f := F) (fun j => (hf j).continuousOn) hs hbd).congr
  rintro ⟨x,t⟩ ⟨hx,_⟩
  change U x t = ∑' j, v x j * wallPhase t ^ j
  change x ∈ Icc 0 L at hx
  rcases hx.1.eq_or_lt with ha|ha
  · simp [← ha,hzero,hz]
  have hi : x ∈ Ioo 0 (2*L) := ⟨ha,hx.2.trans_lt (by linarith)⟩
  have hsum : Summable (fun j => ‖v x j‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => hb j x hx) hs
  exact (reconstruct (continuous_slice h.cont hi) (h.period x hi) (he x hi) hsum t).tsum_eq.symm

end Rotating.Circle

namespace Rotating.TraceReader.Coordinates
open MeasureTheory Energy Filter Set Topology FPW Circle Energy.Coordinates Incident
open scoped Real ENNReal
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096

theorem continuous_edge {Ω Z : Set Plane} {L : ℝ} {U V Ux Uxx Ut Utt : Function2}
    {b : Coordinates (2*L)} {d : ℝ × Angle → Plane} (h : Collar b Ω d)
    (hc : OpenCylinder L V U Ux Uxx Ut Utt)
    (hV : ContinuousOn (Function.uncurry V) (closedRegion (2*L)))
    (hper : ∀ x ∈ Ioo 0 (2*L), Function.Periodic (V x) (2*π))
    (u : H Ω) {F : Wave 2} (into : ∀ z ∈ band (2*L), b.P z ∈ Z)
    (hval : ∀ᵐ z, z ∈ Z → restrictValue Ω u z = F z)
    (he : ∀ x ∈ Ioo 0 (2*L), ∀ t : ℝ, F (b.P (x,t)) = U x t)
    (hzero : ∀ t, U 0 t = 0) :
    ContinuousOn (Function.uncurry U) (closedRegion L) :=
  hc.extension (by linarith [h.pos]) hV hper (curve_cont h u) (curve_zero h u)
    (curve_modes h u hc.cont hc.period (field_slices u into hval he)) hzero

end Rotating.TraceReader.Coordinates
#print axioms Rotating.TraceReader.Coordinates.continuous_edge
