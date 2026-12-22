import ShellCovariance
noncomputable section
namespace Rotating.Pull
open Filter Topology
variable {R X : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

def jac (a b c d : R) := a*d - b*c

def row (a b c d : R) (i : Fin 2) : R × R := if i = 0 then (d,-b) else (-c,a)

/-- adj(DF) times its transpose divided by the determinant. -/
def principal (a b c d : R) (i j : Fin 2) : R :=
  Ring.inverse (jac a b c d) *
    ((row a b c d i).1 * (row a b c d j).1 + (row a b c d i).2 * (row a b c d j).2)

def potential (t : ℝ) (y cutoff : R) (γ : ℝ) : R :=
  let W := Ring.inverse (1 + t • y)
  (γ*t*t) • (cutoff * W * W) - 1

omit [NormedAlgebra ℝ R] [CompleteSpace R] in
theorem principal_one (i j : Fin 2) :
    principal (1:R) 0 0 1 i j = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [principal,jac,row]

omit [CompleteSpace R] in
theorem potential_zero (y cutoff : R) (γ : ℝ) : potential 0 y cutoff γ = -1 := by
  simp [potential]

variable {x : X} {a b c d : X → R}

theorem at_one {f : X → R} (h : AnalyticAt ℝ f x) (e : f x = 1) :
    AnalyticAt ℝ (fun p => Ring.inverse (f p)) x := by
  have h' : AnalyticAt ℝ Ring.inverse (f x) := by
    rw [e]
    exact analyticAt_inverse (𝕜 := ℝ) (1 : Rˣ)
  exact h'.comp h

theorem principal_analytic (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x)
    (hc : AnalyticAt ℝ c x) (hd : AnalyticAt ℝ d x)
    (hj : jac (a x) (b x) (c x) (d x) = 1) (i j : Fin 2) :
    AnalyticAt ℝ (fun p => principal (a p) (b p) (c p) (d p) i j) x := by
  have hi := at_one ((ha.mul hd).sub (hb.mul hc)) hj
  have h1 (k) : AnalyticAt ℝ (fun p => (row (a p) (b p) (c p) (d p) k).1) x := by
    by_cases h : k = 0
    · simpa only [row,if_pos h] using hd
    · simp only [row,if_neg h]
      exact hc.neg
  have h2 (k) : AnalyticAt ℝ (fun p => (row (a p) (b p) (c p) (d p) k).2) x := by
    by_cases h : k = 0
    · simp only [row,if_pos h]
      exact hb.neg
    · simpa only [row,if_neg h] using ha
  exact hi.mul (((h1 i).mul (h1 j)).add ((h2 i).mul (h2 j)))

theorem potential_analytic {t : X → ℝ} {y : X → R}
    (ht : AnalyticAt ℝ t x) (hy : AnalyticAt ℝ y x)
    (h0 : t x = 0) (cutoff : R) (γ : ℝ) :
    AnalyticAt ℝ (fun p => potential (t p) (y p) cutoff γ) x := by
  have hi := at_one ((analyticAt_const (v := (1:R))).add (ht.smul hy)) (by simp [h0])
  exact ((((analyticAt_const (v := γ)).mul ht).mul ht).smul
    (((analyticAt_const (v := cutoff)).mul hi).mul hi)).sub analyticAt_const

end Rotating.Pull
#print axioms Rotating.Pull.principal_analytic
#print axioms Rotating.Pull.potential_analytic
