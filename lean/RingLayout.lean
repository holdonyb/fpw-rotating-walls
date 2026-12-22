import PlanarReturn

noncomputable section
namespace Rotating.Energy
open MeasureTheory Set Filter Topology Metric Dilation Shell Weak
open scoped ENNReal
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096
namespace Mask

variable {z : Plane} (f : ContDiffBump z)

def down : Mask where
  a := f
  smooth := f.contDiff
  growth := f.hasCompactSupport.hasTemperateGrowth f.contDiff
  bounded := f.continuous.memLp_top_of_hasCompactSupport f.hasCompactSupport volume
  boundedD i := by
    have hc : ContDiff ℝ 1 (f : Plane → ℝ) := f.contDiff (n := 1)
    have hd : Continuous (partialR i f) :=
      (hc.continuous_fderiv_apply (by simp)).comp (continuous_id.prodMk continuous_const)
    exact hd.memLp_top_of_hasCompactSupport (f.hasCompactSupport.fderiv_apply ℝ _) volume

def up : Mask where
  a := fun x => 1 - f x
  smooth := contDiff_const.sub f.contDiff
  growth := (Function.HasTemperateGrowth.const (1:ℝ)).sub (down f).growth
  bounded := by
    apply memLp_top_of_bound ((continuous_const.sub f.continuous).aestronglyMeasurable) 1
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr f.le_one)]
    exact sub_le_self _ f.nonneg
  boundedD i := by
    have he : partialR i (fun x => 1 - f x) = -partialR i f := by
      funext x
      have hc : ContDiff ℝ 1 (f : Plane → ℝ) := f.contDiff (n := 1)
      unfold partialR
      change fderiv ℝ ((fun _ : Plane => (1:ℝ)) - (f : Plane → ℝ)) x _ = _
      rw [((hasFDerivAt_const (𝕜 := ℝ) (1:ℝ) x).sub
        (hc.differentiable (by simp) x).hasFDerivAt).fderiv]
      simp
    rw [he]
    exact ((down f).boundedD i).neg

theorem down_inside {x : Plane} (h : dist x z < f.rIn) :
    (down f).a =ᶠ[𝓝 x] fun _ => 1 := f.eventuallyEq_one_of_mem_ball h

theorem down_outside {x : Plane} (h : f.rOut < dist x z) :
    (down f).a =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [(isOpen_lt continuous_const
    (continuous_id.dist (continuous_const (y := z)))).mem_nhds h] with y hy
  exact f.zero_of_le_dist (le_of_lt hy)

theorem up_inside {x : Plane} (h : dist x z < f.rIn) :
    (up f).a =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [down_inside f h] with y hy
  exact sub_eq_zero.mpr hy.symm

theorem up_outside {x : Plane} (h : f.rOut < dist x z) :
    (up f).a =ᶠ[𝓝 x] fun _ => 1 := by
  filter_upwards [down_outside f h] with y hy
  exact (congrArg (fun t : ℝ => 1-t) hy).trans (sub_zero _)

theorem up_support : tsupport (up f).a ⊆ (ball z f.rIn)ᶜ := by
  apply closure_minimal _ isOpen_ball.isClosed_compl
  intro x hx hy
  exact hx (up_inside f hy).eq_of_nhds

theorem down_away : (down f).Away {x | dist x z ∈ Icc f.rIn f.rOut} := by
  intro x hx
  change dist x z ∉ Icc f.rIn f.rOut at hx
  rcases not_and_or.mp hx with h|h
  · exact ⟨1,down_inside f (lt_of_not_ge h)⟩
  exact ⟨0,down_outside f (lt_of_not_ge h)⟩

theorem up_away : (up f).Away {x | dist x z ∈ Icc f.rIn f.rOut} := by
  intro x hx
  change dist x z ∉ Icc f.rIn f.rOut at hx
  rcases not_and_or.mp hx with h|h
  · exact ⟨0,up_inside f (lt_of_not_ge h)⟩
  exact ⟨1,up_outside f (lt_of_not_ge h)⟩

end Mask

namespace ReturnRings
open Mask
variable (A : ℝ)

def around (h : 0 < A) : ReturnRings where
  r := ⟨0,A+2,A+3,A+4,by linarith,by linarith,by linarith⟩
  e := A+5
  f := A+6
  gap := by change A+4 < A+5; linarith
  last := by linarith

def second (h : 0 < A) : ContDiffBump (0:Plane) := ⟨A+3,A+4,by linarith,by linarith⟩
def lastCut (h : 0 < A) : ContDiffBump (0:Plane) := ⟨A+5,A+6,by linarith,by linarith⟩

theorem fixed_layout (h : 0 < A) (K : Set Plane) (hk : K ⊆ closedBall 0 A)
    {R : ℝ} (hr : A+6 < R) :
    (around A h).Layout (domain R \ K) R (up (second A h)) (down (lastCut A h)) := by
  have hI : (around A h).I = closedBall (0:Plane) (A+2) := by
    ext x
    simp [around,I,annulus,mem_closedBall,norm_nonneg]
  constructor
  · exact sdiff_subset
  · rintro x ⟨hx,hx'⟩
    refine ⟨hx,fun he => (up_support (second A h) hx') ?_⟩
    have ht := hk he
    rw [mem_closedBall] at ht
    change dist x 0 < A+3
    linarith
  · rw [hI]
    exact closedBall_subset_ball (by linarith)
  · intro x hx
    have ht : ‖x‖ ≤ A+6 := hx.2
    rw [domain,mem_ball,dist_zero_right]
    exact ht.trans_lt hr
  · change tsupport ⇑(lastCut A h) ⊆ domain R
    rw [ContDiffBump.tsupport_eq]
    exact closedBall_subset_ball hr
  · simpa only [S,annulus,dist_zero_right,around,second] using up_away (second A h)
  · simpa only [O,annulus,dist_zero_right,around,lastCut] using down_away (lastCut A h)
  · intro x hx
    apply up_inside
    rw [hI,mem_closedBall] at hx
    change dist x 0 < A+3
    linarith
  · intro x hx
    apply up_outside
    have ht : A+5 ≤ ‖x‖ := hx.1
    rw [dist_zero_right]
    change A+4 < ‖x‖
    linarith
  · intro x hx
    apply (lastCut A h).one_of_mem_closedBall
    have ht : ‖x‖ ≤ A+4 := hx.2
    rw [mem_closedBall,dist_zero_right]
    change ‖x‖ ≤ A+5
    linarith
  · intro x hx
    apply (lastCut A h).one_of_mem_closedBall
    rw [hI,mem_closedBall] at hx
    change dist x 0 ≤ A+5
    linarith
  · rw [hI,interior_closedBall _ (by linarith : A+2 ≠ 0),closure_ball _ (by linarith : A+2 ≠ 0)]

theorem perforated (h : 0 < A) :
    ∃ R > A+6, (∃ L : H (domain R) ≃L[ℝ] Dual (H (domain R)),
        ∀ u, L u = helm (domain R) u) ∧
      ∀ K : Set Plane, K ⊆ closedBall 0 A →
        (around A h).Layout (domain R \ K) R (up (second A h)) (down (lastCut A h)) := by
  obtain ⟨R,hr,hi⟩ := physical_disk (A+6)
  have he := (max_lt_iff.mp hr).1
  exact ⟨R,he,hi,fun K hk => fixed_layout A h K hk he⟩

end ReturnRings
end Rotating.Energy
#print axioms Rotating.Energy.Mask.up
#print axioms Rotating.Energy.ReturnRings.perforated
