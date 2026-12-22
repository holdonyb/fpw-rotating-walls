import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith

/-! Quantitative implicit step on a *fixed* closed ball of shapes. -/
noncomputable section
namespace Rotating
open Metric Set Filter Topology
open scoped NNReal
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem projected_zero (D : X ≃L[ℝ] Y) (F : X → Y) (x : X) (r : ℝ) (hr : 0 < r)
    (small : ‖D.symm (F x)‖ ≤ r / 2)
    (df : ∀ y ∈ closedBall x r, DifferentiableAt ℝ F y)
    (bound : ∀ y ∈ closedBall x r,
      ‖ContinuousLinearMap.id ℝ X - (D.symm : Y →L[ℝ] X).comp (fderiv ℝ F y)‖ ≤ 1/2) :
    ∃ y ∈ closedBall x r, F y = 0 ∧ dist y x ≤ 2 * ‖D.symm (F x)‖ := by
  let T : X → X := fun y => y - D.symm (F y)
  let K : ℝ≥0 := ⟨1/2, by norm_num⟩
  have hk : (K : ℝ) = 1/2 := rfl
  have hl : LipschitzOnWith K T (closedBall x r) := by
    refine (convex_closedBall x r).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (f' := fun y => ContinuousLinearMap.id ℝ X -
        (D.symm : Y →L[ℝ] X).comp (fderiv ℝ F y)) ?_ ?_
    · intro y hy
      exact ((hasFDerivAt_id y).sub
        ((D.symm : Y →L[ℝ] X).hasFDerivAt.comp y (df y hy).hasFDerivAt)).hasFDerivWithinAt
    · intro y hy
      exact_mod_cast (show _ ≤ (K : ℝ) from bound y hy)
  have hx := mem_closedBall_self (x := x) hr.le
  have he : dist (T x) x = ‖D.symm (F x)‖ := by simp [T]
  have hest : ∀ y ∈ closedBall x r, dist (T y) x ≤ 1/2 * dist y x + ‖D.symm (F x)‖ := by
    intro y hy
    have h := hl.dist_le_mul y hy x hx
    rw [hk] at h
    exact (dist_triangle (T y) (T x) x).trans (add_le_add h he.le)
  have hm : MapsTo T (closedBall x r) (closedBall x r) := by
    intro y hy
    exact mem_closedBall.mpr (by linarith [hest y hy,mem_closedBall.mp hy])
  have hc : ContractingWith K (hm.restrict T _ _) :=
    ⟨by exact_mod_cast (show (K : ℝ) < 1 by rw [hk]; norm_num),
      LipschitzWith.of_dist_le_mul fun a b => hl.dist_le_mul a a.property b b.property⟩
  obtain ⟨y,hy,hfix,_⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete hm hc hx (edist_ne_top _ _)
  change T y = y at hfix
  have est := hest y hy
  rw [hfix] at est
  refine ⟨y,hy,?_,by linarith⟩
  apply D.symm.injective
  rw [map_zero]
  exact sub_eq_self.mp hfix

end Rotating

