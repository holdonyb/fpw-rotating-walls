import SpectralShape
noncomputable section
namespace Rotating.Shape.Spectral
open Set Filter Topology Metric FPW FPW.ModeBanach FPW.CenterParameters FPW.StripPacked
open Energy Energy.Meridian Energy.PlaneTransfer
open scoped Real ComplexConjugate
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 85000
set_option synthInstance.maxSize 4096

open EndTrace
variable {q : ℕ}

def last (U : Band) (n : ℤ) := raw 5 U n T
theorem last_bound (hq : q ≤ 5) (U : Band) :
    Summable (fun n => (stripBracket n ^ q * ‖last U n‖)^2) ∧
    Real.sqrt (∑' n, (stripBracket n ^ q * ‖last U n‖)^2) ≤ ‖U‖ := by
  have hm := raw_mem hT 5 U
  have hl (n : ℤ) : ‖last U n‖ ≤ stripModeSup T (stripFreq n) (raw 5 U n) := by
    have h := le_stripModeSup (stripFreq n) (hm.1 n) (right_mem_Icc.mpr hT.le)
    simpa [stripWeight,stripDepth,hT.le,last] using h
  have h := strip_l2_bound (u := stripColumn T 5 (raw 5 U))
    (v := fun n => stripBracket n ^ q * ‖last U n‖) zero_le_one hm.2
    (fun n => ⟨mul_nonneg (pow_nonneg (stripBracket_nonneg _) _) (norm_nonneg _),
      by
        rw [one_mul]
        exact mul_le_mul (pow_le_pow_right₀ (stripBracket_one_le _) hq)
          (hl n) (norm_nonneg _) (pow_nonneg (stripBracket_nonneg _) _)⟩)
  exact ⟨h.1,h.2.trans_eq (by rw [one_mul];exact raw_norm hT 5 U)⟩

def sample (hq : q ≤ 5) : Band →L[ℂ] StripEndpoint := by
  let F : Band →ₗ[ℂ] StripEndpoint :=
    { toFun := fun U => packEnd q (last_bound hq U).1
      map_add' := by
        intro U V
        apply ext_at q
        rw [endpoint_add,endpoint_packEnd,endpoint_packEnd,endpoint_packEnd]
        exact funext fun n => raw_add 5 U V n T
      map_smul' := by
        intro r U
        apply ext_at q
        rw [RingHom.id_apply,endpoint_smul,endpoint_packEnd,endpoint_packEnd]
        exact funext fun n => raw_smul 5 r U n T }
  refine F.mkContinuous 1 (fun U => ?_)
  change ‖packEnd q (last_bound hq U).1‖ ≤ _
  rw [← endpoint_norm q,endpoint_packEnd,one_mul]
  exact (last_bound hq U).2

def directions (p : Place) : Frame := fun q i =>
  if h : order q ≤ 5 then sample h (tangentCol p i) else 0

theorem directions_an (p : Place) (q : ℕ) (i : Fin 2) :
    AnalyticAt ℝ (fun p => directions p q i) p := by
  by_cases h : order q ≤ 5
  · simp only [directions,dif_pos h]
    exact (((sample h).restrictScalars ℝ).analyticAt _).comp (tangent_an i _)
  simp only [directions,dif_neg h]
  exact analyticAt_const

def speedEnd (p : Place) (i : Fin 2) := value (tangentCol p i) T

theorem directions_eq (p : Place) (hq : q < 6) (i : Fin 2) (k : ℤ) :
    tangent q (directions p q i) k = Circle.mean k (speedEnd p i) := by
  have h : order q ≤ 5 := by unfold order;omega
  rw [speedEnd,mean_value _ (right_mem_Icc.mpr hT.le),directions,dif_pos h]
  exact congrFun (endpoint_packEnd _ (last_bound h (tangentCol p i)).1) k

theorem end_deriv (g : Space) (t θ : ℝ) :
    HasDerivAt ((mainSurface g t).P T)
      (turn90 ((mainSurface g t).X T θ)) θ := by
  change HasDerivAt (fun y => E (0 + wallPhase (-t) *
    WarpCylinder.P a (WarpCylinder.coeff L s g) (WarpCylinder.coord T y)))
    (turn90 (E (wallPhase (-t)*WarpCylinder.P₁ a (WarpCylinder.coeff L s g)
      (WarpCylinder.coord T θ)))) θ
  rw [← E_I,mul_left_comm Complex.I (wallPhase _)]
  exact E.hasFDerivAt.comp_hasDerivAt θ (((WarpCylinder.P_t a
    (WarpCylinder.coeff_shapeData hL.le s g) hs (right_mem_Icc.mpr hT.le) θ).const_mul
      (wallPhase (-t))).const_add 0)

end Rotating.Shape.Spectral
#print axioms Rotating.Shape.Spectral.directions_an
#print axioms Rotating.Shape.Spectral.directions_eq
#print axioms Rotating.Shape.Spectral.end_deriv
