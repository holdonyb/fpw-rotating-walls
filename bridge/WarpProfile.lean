import WarpBodies
import DiskProfile
noncomputable section
namespace Rotating.Shape
open Set Filter Topology Metric FPW FPW.ModeBanach FPW.CenterParameters
open Energy Energy.Meridian Energy.PlaneTransfer Energy.ProfileCut
open scoped Real
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 76000
set_option synthInstance.maxSize 4096

open Solid

abbrev pair := Complex.equivRealProdCLM
def axes : XY ≃L[ℝ] Plane := pair.symm.trans E
theorem axes_pair (z : ℂ) : axes (pair z) = E z := congrArg E (pair.symm_apply_apply z)
theorem axes_xy (z : XY) : axes z = xy z.1 z.2 := by
  obtain ⟨w,rfl⟩ := pair.surjective z
  rw [axes_pair,E_xy];rfl

theorem normal_strict (F : XY ≃ₜ Plane) (hf : ContDiff ℝ 1 F) (hg : ContDiff ℝ 1 F.symm)
    (x : XY) : ∃ B : XY →L[ℝ] Plane, HasStrictFDerivAt F B x ∧ Function.Surjective B := by
  have hd := (hf.contDiffAt (x := x)).hasStrictFDerivAt one_ne_zero
  refine ⟨_,hd,?_⟩
  have h := (hf.differentiable one_ne_zero (F.symm (F x))).hasFDerivAt.comp (F x)
    (hg.differentiable one_ne_zero (F x)).hasFDerivAt
  rw [F.symm_apply_apply,show F ∘ F.symm = id from funext F.apply_symm_apply] at h
  intro v
  refine ⟨fderiv ℝ F.symm (F x) v,?_⟩
  exact DFunLike.congr_fun (h.unique (hasFDerivAt_id _)) v

theorem small_regular {r : ℝ} (hr : 0 < r) :
    Orbits.Regular (fun t => (r:ℂ)*wallPhase t) := by
  have hn : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hp (t : ℝ) : wallPhase t ≠ 0 := Complex.exp_ne_zero _
  refine ⟨fun t _ => analyticAt_const.mul (wallPhase_analyticAt _),?_,
    fun t => mul_ne_zero hn (hp t),fun _ _ h => mul_left_cancel₀ hn h⟩
  intro t
  have hd := ((((hasDerivAt_id' t).ofReal_comp.mul_const Complex.I).cexp).const_mul (r:ℂ))
  rw [show (fun t => (r:ℂ)*wallPhase t) = (fun x : ℝ => (r:ℂ)*Complex.exp
    ((x:ℂ)*Complex.I)) from rfl, hd.deriv]
  exact mul_ne_zero hn (mul_ne_zero (Complex.exp_ne_zero _)
    (mul_ne_zero (by simp) Complex.I_ne_zero))

namespace Layout
variable (l : Layout) {r : ℝ} {q : Params}

def profile (q : Params) (r : ℝ) := axes ⁻¹' l.body q r
def piece (q : Params) (r : ℝ) (i : l.Index) := axes ⁻¹' l.disk q r i

theorem piece_smooth (hq : Valid q) (hr : 0 < r) (i : l.Index)
    (c : ℂ) (w : ℝ → ℂ) (hw : Orbits.Regular w)
    (he : frontier (l.disk q r i) = range (fun t => E (c+w t))) :
    SmoothDisk (l.piece q r i) := by
  let F := axes.toHomeomorph.trans (l.normal q hr i)
  have h := l.normal_diff hq hr i
  apply disk_of_wall F _ (fun x _ => normal_strict F
    (h.1.comp axes.contDiff) (axes.symm.contDiff.comp h.2) x) pair (pair c) w hw
  · change frontier (axes.toHomeomorph ⁻¹' l.disk q r i) = _
    rw [← axes.toHomeomorph.preimage_frontier,he]
    ext y
    rw [mem_preimage]
    constructor
    · rintro ⟨θ,hθ⟩
      exact ⟨θ,axes.injective (by dsimp only;rw [← map_add,axes_pair];exact hθ)⟩
    rintro ⟨θ,rfl⟩
    exact ⟨θ,by dsimp only;rw [← map_add];exact (axes_pair _).symm⟩
  rw [piece,normal_eq _ _ hr];rfl

theorem micro_smooth (hq : Valid q) (hr : 0 < r) (j : Fin l.N) :
    SmoothDisk (l.piece q r (some j)) :=
  l.piece_smooth hq hr _ (ringCenter j) _ (small_regular (l.geo.radius_pos j))
    (l.micro_edge q j hr)

end Layout
end Rotating.Shape
#print axioms Rotating.Shape.Layout.micro_smooth
