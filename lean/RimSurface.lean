import RimIncident
import WallExtension

noncomputable section
namespace Rotating.Energy.Meridian
open Set Filter Topology FPW Circle
open scoped Real
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096

def turn90 (v : Plane) : Plane := xy (-(v 1)) (v 0)
def scaleSq (v : Plane) := (v 0)^2 + (v 1)^2

theorem turn90_cont : Continuous turn90 := by unfold turn90 xy; fun_prop
theorem scaleSq_cont : Continuous scaleSq := by unfold scaleSq; fun_prop

theorem rotated_trace (A : Hess 2) (v : Plane) :
    A v v + A (turn90 v) (turn90 v) = (↑(scaleSq v) : ℂ) * diagonalSum 2 A := by
  unfold scaleSq turn90
  conv_lhs => lhs; rw [← both v]
  simp only [xy,diagonal_apply,Fin.sum_univ_two,map_add,map_smul,
    add_apply,smul_apply,Complex.real_smul]
  push_cast
  ring

abbrev Path2 := ℝ → ℝ → Plane
structure Surface (L : ℝ) where
  P : Path2
  X : Path2
  D : Path2
  cont : ContinuousOn (Function.uncurry P) (closedRegion (2*L))
  cont_x : ContinuousOn (Function.uncurry X) (closedRegion (2*L))
  cont_xx : ContinuousOn (Function.uncurry D) (region (2*L))
  period : ∀ x ∈ Icc 0 (2*L), Function.Periodic (P x) (2*π)
  period_x : ∀ x ∈ Icc 0 (2*L), Function.Periodic (X x) (2*π)
  dx : ∀ x ∈ Ioo 0 (2*L), ∀ t, HasDerivAt (fun r => P r t) (X x t) x
  dt : ∀ x ∈ Ioo 0 (2*L), ∀ t, HasDerivAt (P x) (turn90 (X x t)) t
  dxx : ∀ x ∈ Ioo 0 (2*L), ∀ t, HasDerivAt (fun r => X r t) (D x t) x
  dtt : ∀ x ∈ Ioo 0 (2*L), ∀ t,
    HasDerivAt (fun s => turn90 (X x s)) (-(D x t)) t

namespace Surface
variable {L : ℝ} (p : Surface L) (w : Wave 2)
def U : Function2 := fun x t => w (p.P x t)
def Ux : Function2 := fun x t => fderiv ℝ w (p.P x t) (p.X x t)
def Ut : Function2 := fun x t => fderiv ℝ w (p.P x t) (turn90 (p.X x t))
def Uxx : Function2 := fun x t =>
  fderiv ℝ (fderiv ℝ w) (p.P x t) (p.X x t) (p.X x t) + fderiv ℝ w (p.P x t) (p.D x t)
def Utt : Function2 := fun x t =>
  fderiv ℝ (fderiv ℝ w) (p.P x t) (turn90 (p.X x t)) (turn90 (p.X x t)) +
    fderiv ℝ w (p.P x t) (-(p.D x t))
def coeff (μ τ : ℝ) : Function2 := fun x t =>
  ↑(scaleSq (p.X x t)) * zeroth μ τ (p.P x t 1)

theorem coeff_cont (μ τ : ℝ)
    (hp : ∀ x ∈ Icc 0 (2*L), ∀ t, 0 < 1+τ*p.P x t 1) :
    ContinuousOn (Function.uncurry (p.coeff μ τ)) (closedRegion (2*L)) := by
  have hy := (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ).continuous.comp_continuousOn p.cont
  have ha : ContinuousOn (fun q : ℝ × ℝ => 1+τ*p.P q.1 q.2 1) (closedRegion (2*L)) :=
    continuousOn_const.add (continuousOn_const.mul hy)
  exact (Complex.ofRealCLM.continuous.comp_continuousOn
    (scaleSq_cont.comp_continuousOn p.cont_x)).mul
      (continuousOn_const.sub (Complex.ofRealCLM.continuous.comp_continuousOn
        (continuousOn_const.div (ha.pow 2) (fun z hz => pow_ne_zero _ (hp z.1 hz.1 z.2).ne'))))

theorem coeff_period (μ τ : ℝ) (x) (hx : x ∈ Icc 0 (2*L)) :
    Function.Periodic (p.coeff μ τ x) (2*π) := by
  intro t
  rw [coeff,coeff,p.period x hx t,p.period_x x hx t]

theorem period_U (x) (hx : x ∈ Icc 0 (2*L)) : Function.Periodic (p.U w x) (2*π) :=
  fun t => congrArg w (p.period x hx t)

theorem openCylinder (μ τ : ℝ)
    (hw : ∀ x ∈ Ioo 0 (2*L), ∀ t, ContDiffAt ℝ 2 w (p.P x t))
    (he : ∀ x ∈ Ioo 0 (2*L), ∀ t,
      lap w (p.P x t) + zeroth μ τ (p.P x t 1) * w (p.P x t) = 0) :
    OpenCylinder L (p.coeff μ τ) (p.U w) (p.Ux w) (p.Uxx w) (p.Ut w) (p.Utt w) := by
  have hD (x) (hx : x ∈ Ioo 0 (2*L)) (t) :=
    (hw x hx t).fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)
  have hc := p.cont.mono (Set.prod_mono Ioo_subset_Icc_self (Subset.refl _))
  have hX := p.cont_x.mono (Set.prod_mono Ioo_subset_Icc_self (Subset.refl _))
  have hT := turn90_cont.comp_continuousOn hX
  have h1 : ContinuousOn (fderiv ℝ w ∘ Function.uncurry p.P) (region (2*L)) :=
    fun z hz => ((hw z.1 hz.1 z.2).continuousAt_fderiv (by simp)).comp_continuousWithinAt
      (f := Function.uncurry p.P) (hc z hz)
  have h2 : ContinuousOn (fderiv ℝ (fderiv ℝ w) ∘ Function.uncurry p.P) (region (2*L)) :=
    fun z hz => ((hD z.1 hz.1 z.2).continuousAt_fderiv (by simp)).comp_continuousWithinAt
      (f := Function.uncurry p.P) (hc z hz)
  refine ⟨fun z hz => (hw z.1 hz.1 z.2).continuousAt.comp_continuousWithinAt
      (f := Function.uncurry p.P) (hc z hz),
    h1.clm_apply hX,((h2.clm_apply hX).clm_apply hX).add (h1.clm_apply p.cont_xx),
    h1.clm_apply hT,((h2.clm_apply hT).clm_apply hT).add (h1.clm_apply p.cont_xx.neg),
    ?_,?_,?_,?_,fun x hx => p.period_U _ x (Ioo_subset_Icc_self hx),?_⟩
  · exact fun x hx t => ((hw x hx t).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
      x (p.dx x hx t)
  · exact fun x hx t => (((hD x hx t).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      x (p.dx x hx t)).clm_apply (p.dxx x hx t)
  · exact fun x hx t => ((hw x hx t).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
      t (p.dt x hx t)
  · exact fun x hx t => (((hD x hx t).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      t (p.dt x hx t)).clm_apply (p.dtt x hx t)
  intro x hx t
  have h := he x hx t
  rw [lap_formula ((hD x hx t).differentiableAt (by simp))] at h
  rw [Uxx,Utt,coeff,U,map_neg]
  linear_combination (rotated_trace (fderiv ℝ (fderiv ℝ w) (p.P x t)) (p.X x t)) +
    (↑(scaleSq (p.X x t)) : ℂ) * h

end Surface
end Rotating.Energy.Meridian
#print axioms Rotating.Energy.Meridian.Surface.openCylinder
