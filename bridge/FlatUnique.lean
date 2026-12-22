import PlaneTransfer
import FPW.FluxLimit

noncomputable section
namespace Rotating.Energy.PlaneTransfer
open MeasureTheory Set Filter Topology Metric FPW FPW.RegularFourier ProfileCut
open scoped Real RealInnerProductSpace
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096

variable {a b c : ℝ} {D : Set ℂ} {u : Field}

theorem flow_as_pair (m : Mask) (w : Wave 2) (z : ℂ) :
    m.flow w (E z) = (Flow.pair (w ∘ E) (m.a ∘ E) z).im := by
  have h (v : ℂ) : fderiv ℝ (m.a ∘ E) z v = fderiv ℝ m.a (E z) (E v) := by
    rw [E.comp_right_fderiv]
    rfl
  rw [Mask.flow,Fin.sum_univ_two,Flow.pair,h,h,pullD,pullD,one_axis,im_axis]
  simp [partialR,partialD,Complex.mul_im,Complex.mul_re]
  ring

theorem flux_of_zero (hc : 0 ≤ c) (ha : c < a) (hab : a < b)
    (ho : IsOpen D) (hout : ∀ z, c < ‖z‖ → z ∈ D)
    (hu : Continuous u) (hz : ∀ x ∉ D, u x = 0) (he : Helmholtz 1 u D) :
    (∫ x, (ProfileCut.mask (hc.trans_lt ha) hab).flow (u ∘ E.symm) x) = 0 := by
  let φ := base a b ∘ E
  have hd : ContDiff ℝ 1 φ := ((contDiff_infty.mp (ProfileCut.regular (hc.trans_lt ha) hab)) 1).comp
    E.contDiff
  have hk : HasCompactSupport φ := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:ℂ) b)
    intro x hx
    rw [mem_closedBall,dist_zero_right]
    exact le_of_not_gt fun h => hx (right hab (by rw [norm_E]; exact h.le))
  have ht : tsupport (fderiv ℝ φ) ⊆ D := by
    have hs : tsupport (fderiv ℝ φ) ⊆ {z | a ≤ ‖z‖} := by
      apply closure_minimal _ (isClosed_le continuous_const continuous_norm)
      intro z hz
      by_contra hn
      have hl : ‖E z‖ < a := by rw [norm_E]; exact lt_of_not_ge hn
      have he' : φ =ᶠ[𝓝 z] fun _ => 1 := (small hab hl).comp_tendsto (E.continuous.tendsto z)
      exact hz (by rw [he'.fderiv_eq,fderiv_const_apply])
    exact hs.trans (fun z h => hout z (ha.trans_le h))
  have hp (z : ℂ) : 0 ≤ φ z := Real.smoothTransition.nonneg _
  have hzero := Flow.flux_zero ho hu hz he hd hk ht hp
  have hm : MeasurableEmbedding coords := coords.toHomeomorph.measurableEmbedding
  rw [← coords.measurePreserving.integral_comp hm]
  refine Eq.trans ?_ hzero
  apply integral_congr_ae
  exact .of_forall fun z => by
    have h := flow_as_pair (ProfileCut.mask (hc.trans_lt ha) hab) (u ∘ E.symm) z
    rw [Function.comp_assoc,E.symm_comp_self,Function.comp_id] at h
    exact h

/-- The homogeneous Dirichlet uniqueness principle used at the planar
limit only requires a continuous zero extension and the Sommerfeld limit. -/
theorem dirichlet (hc : 0 ≤ c)
    (ho : IsOpen D) (hcon : IsPreconnected D) (hout : ∀ z, c < ‖z‖ → z ∈ D)
    (hu : Continuous u) (hz : ∀ x ∉ D, u x = 0) (he : Helmholtz 1 u D)
    (hs : Sommerfeld 1 u) : ∀ z ∈ D, u z = 0 := by
  let w := u ∘ E.symm
  have hw : w ∘ E = u := by ext z; simp [w]
  have h := PlanarUnique.polar ho he hc hout hs
  have ha : c < c+1 := by linarith
  have hab : c+1 < c+2 := by linarith
  have hv := circle_zero h ha hab w
    (fun r _ t => by rw [trace,← hw,Function.comp_apply,pt])
    (fun r _ t => by rw [radial,← hw,pullD,pt];rfl)
    (flux_of_zero hc ha hab ho hout hu hz he)
  have hnorm : c < ‖((c+1:ℝ):ℂ)‖ := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hc.trans_lt ha)]
    exact ha
  apply PlanarUnique.continuation ho hcon he
  refine ⟨_,hout _ hnorm,?_⟩
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hnorm)] with z h'
  simpa only [trace,point,oscExp,Complex.norm_mul_exp_arg_mul_I] using hv ‖z‖ h' z.arg

end Rotating.Energy.PlaneTransfer
#print axioms Rotating.Energy.PlaneTransfer.dirichlet
