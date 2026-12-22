import SiteCopy
import LogCollar
noncomputable section
namespace Rotating.Shape
open Set Filter Topology Metric FPW FPW.ModeBanach FPW.WarpCylinder FPW.CenterParameters
open Energy Energy.Meridian Energy.PlaneTransfer Energy.ProfileCut
open scoped Real
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 72000
set_option synthInstance.maxSize 4096

theorem E_xy (z : ℂ) : E z = xy z.re z.im := by
  ext i
  change coords z i = _
  fin_cases i <;> simp [coords]

theorem E_I (z : ℂ) : E (Complex.I * z) = turn90 (E z) := by
  simp [E_xy,turn90]

theorem E_sq (z : ℂ) : scaleSq (E z) = ‖z‖^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [scaleSq,E_xy,sq]

theorem exp_period (x t : ℝ) : Complex.exp (WarpCylinder.coord x (t+2*π)) = Complex.exp (WarpCylinder.coord x t) := by
  rw [WarpCylinder.coord, WarpCylinder.coord, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
    add_mul, ← add_assoc]
  exact Complex.exp_periodic _

theorem P₁_period (r : ℝ) (u : ℤ → ℂ) (x t : ℝ) :
    P₁ r u (WarpCylinder.coord x (t+2*π)) = P₁ r u (WarpCylinder.coord x t) := by
  simp only [P₁, jet, mode, Complex.exp_int_mul, exp_period]

variable {J : ℝ} {u : ℤ → ℂ}

theorem warp_cont {p : ℂ → ℂ} (hp : ContinuousOn p (strip (2*J))) :
    ContinuousOn (fun z : ℝ × ℝ => p (WarpCylinder.coord z.1 z.2)) (Circle.closedRegion (2*J)) := by
  have hc : Continuous (fun z : ℝ × ℝ => WarpCylinder.coord z.1 z.2) := by unfold WarpCylinder.coord;fun_prop
  exact hp.comp hc.continuousOn (fun z hz => coord_mem hz.1 z.2)

theorem warp_jets (r : ℝ) (hu : shapeData (2*J) s u) :
    ContinuousOn (P r u) (strip (2*J)) ∧ ContinuousOn (P₁ r u) (strip (2*J)) ∧
    ContinuousOn (P₂ r u) (strip (2*J)) := by
  have h := fun k (hk : k ≤ 2) => jet_continuousOn hu (show 4 ≤ s by decide) hk
  have hc := (continuous_const (y := (r:ℂ))).mul Complex.continuous_exp
  exact ⟨hc.continuousOn.mul (continuousOn_const.add (h 0 (by decide))),
    hc.continuousOn.mul ((continuousOn_const.add (h 0 (by decide))).add (h 1 (by decide))),
    hc.continuousOn.mul (((continuousOn_const.add (h 0 (by decide))).add
      (continuousOn_const.mul (h 1 (by decide)))).add (h 2 (by decide)))⟩

def warp (r : ℝ) (hu : shapeData (2*J) s u) (c v : ℂ) : Surface J where
  P x t := E (c + v * P r u (WarpCylinder.coord x t))
  X x t := E (v * P₁ r u (WarpCylinder.coord x t))
  D x t := E (v * P₂ r u (WarpCylinder.coord x t))
  cont := E.continuous.comp_continuousOn (continuousOn_const.add
    (continuousOn_const.mul (warp_cont (warp_jets r hu).1)))
  cont_x := E.continuous.comp_continuousOn
    (continuousOn_const.mul (warp_cont (warp_jets r hu).2.1))
  cont_xx := (E.continuous.comp_continuousOn
    (continuousOn_const.mul (warp_cont (warp_jets r hu).2.2))).mono
      (Set.prod_mono Ioo_subset_Icc_self (Subset.refl _))
  period x _ t := by dsimp only;rw [P_eq_of_exp_eq r u (exp_period x t)]
  period_x x _ t := by dsimp only;rw [P₁_period]
  dx x hx t := E.hasFDerivAt.comp_hasDerivAt x
    ((((P_x r hu (show 4 ≤ s by decide) (Ioo_subset_Icc_self hx) t).hasDerivAt
      (Icc_mem_nhds hx.1 hx.2)).const_mul v).const_add c)
  dt x hx t := by
    rw [← E_I,mul_left_comm Complex.I v]
    exact E.hasFDerivAt.comp_hasDerivAt t (((P_t r hu (show 4 ≤ s by decide)
      (Ioo_subset_Icc_self hx) t).const_mul v).const_add c)
  dxx x hx t := E.hasFDerivAt.comp_hasDerivAt x
    (((P_xx r hu (show 4 ≤ s by decide) (Ioo_subset_Icc_self hx) t).hasDerivAt
      (Icc_mem_nhds hx.1 hx.2)).const_mul v)
  dtt x hx t := by
    simp_rw [← E_I,mul_left_comm Complex.I v,← map_neg,← mul_neg]
    exact E.hasFDerivAt.comp_hasDerivAt t ((P_tt r hu (show 4 ≤ s by decide)
      (Ioo_subset_Icc_self hx) t).const_mul v)

end Rotating.Shape
#print axioms Rotating.Shape.warp
#print axioms Rotating.Shape.E_sq
