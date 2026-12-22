import Rotating.Strip
import Rotating.Contract

/-! A sufficient construction criterion. The physical family and the
uniform derivative estimates remain obligations of the caller. -/
noncomputable section
namespace Rotating
open FPW.ModeBanach FPW.WallProjection Metric Set
variable {n : ℕ} {k L : ℝ} {d : Point n} {s K : ℕ}

/-- Physical data before solving for the second zero wall.  The larger
obstacle is only tested through its boundary parametrization. -/
structure Trial (k : ℝ) (d : Point n) (hL : 0 < L) (hs : 1 ≤ s) (K : ℕ) where
  inner : Set (Point n)
  outer : Set (Point n)
  sc : Wave n
  amp : Wave n
  nonempty : inner.Nonempty
  nested : inner ⊂ outer
  strict : closure inner ⊂ closure outer
  physical : solves k d inner sc amp
  column : Column hL hs K
  legalOnZero : (∀ θ, middleValue L (s+1) column.packed θ = 0) → admissible inner ∧ admissible outer
  slope : (column.du 1 L).re ≠ 0
  trace : ∀ x ∈ frontier outer, x ∈ frontier inner ∨
    ∃ (θ : ℝ) (a : ℂ), a ≠ 0 ∧
      total k d sc x = a * middleValue L (s+1) column.packed θ

theorem Trial.finish {hL : 0 < L} {hs : 1 ≤ s}
    (t : Trial k d hL hs K) {c : ℝ} (hc : c ≠ 0) (hz : t.column.projected c = 0) :
    collision k d := by
  have hmid := (t.column.exact_zero hc hz t.slope).2
  refine ⟨t.inner,t.outer,t.sc,t.amp,(t.legalOnZero hmid).1,(t.legalOnZero hmid).2,t.nonempty,
    t.nonempty.mono t.nested.1,t.nested,t.strict,t.physical,t.physical.restrict t.nested.1 ?_⟩
  intro x hx
  rcases t.trace x hx with h | ⟨θ,a,_,he⟩
  · exact t.physical.2.1 x h
  · rw [he,hmid,mul_zero]

theorem collision_of_trials {hL : 0 < L} {hs : 1 ≤ s} {c : ℝ} (hc : c ≠ 0)
    (D : Space ≃L[ℝ] Space) (F : Space → Space) (x : Space) (r : ℝ) (hr : 0 < r)
    (family : ∀ g ∈ closedBall x r, ∃ t : Trial k d hL hs K, F g = t.column.projected c)
    (small : ‖D.symm (F x)‖ ≤ r / 2)
    (df : ∀ y ∈ closedBall x r, DifferentiableAt ℝ F y)
    (bound : ∀ y ∈ closedBall x r,
      ‖ContinuousLinearMap.id ℝ Space - (D.symm : Space →L[ℝ] Space).comp
        (fderiv ℝ F y)‖ ≤ 1/2) : collision k d := by
  obtain ⟨y,hy,hz,_⟩ := projected_zero D F x r hr small df bound
  obtain ⟨t,ht⟩ := family y hy
  exact t.finish hc (ht.symm.trans hz)

end Rotating

