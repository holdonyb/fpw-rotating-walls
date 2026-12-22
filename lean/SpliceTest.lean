import InverseTest
import Packet

noncomputable section
namespace Rotating
open Filter Topology Set MeasureTheory
variable {n : ℕ} {u v : Wave n} {x : Point n}

theorem lap_add_at (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    lap (u+v) x = lap u x + lap v x := by
  have h1 := (hu.fderiv_right (by norm_num : (1 : WithTop ℕ∞)+1 ≤ 2)).differentiableAt (by simp)
  have h2 := (hv.fderiv_right (by norm_num : (1 : WithTop ℕ∞)+1 ≤ 2)).differentiableAt (by simp)
  have eq : fderiv ℝ (u+v) =ᶠ[𝓝 x] fderiv ℝ u + fderiv ℝ v := by
    filter_upwards [hu.eventually (by simp),
      hv.eventually (by simp)] with y h k
    exact ((h.differentiableAt (by norm_num)).hasFDerivAt.add
      (k.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  rw [lap_formula ((h1.add h2).congr_of_eventuallyEq eq),lap_formula h1,lap_formula h2,
    eq.fderiv_eq,(h1.hasFDerivAt.add h2.hasFDerivAt).fderiv,map_add]

theorem physical_splice (hn : 2 ≤ n) (d : Point n) (D : Set (Point n))
    {f w : Wave n} (hc : ContDiff ℝ 2 f) (hs : HasCompactSupport f)
    (hw : HasCompactSupport w) (hb : ContinuousOn (total 1 d w) Dᶜ)
    (hz : ∀ x ∈ frontier D, total 1 d w x + freeField f x = 0)
    (hd : ContDiffOn ℝ 2 (total 1 d w) (closure D)ᶜ)
    (balance : ∀ x ∈ (closure D)ᶜ, lap (total 1 d w) x + total 1 d w x = f x) :
    solves 1 d D (w + freeField f) (sourceFar volume f (greenAmp n)) := by
  obtain ⟨h1,h2,h3⟩ := true_free_inverse hn hc hs
  obtain ⟨R,hR⟩ := hw.isBounded.subset_closedBall (0 : Point n)
  have eq : total 1 d (w+freeField f) = total 1 d w + freeField f := by
    funext x; simp [total,add_assoc]
  unfold solves
  rw [eq]
  refine ⟨hb.add h1.continuous.continuousOn,hz,hd.add h1.contDiffOn,?_,same_tail (R := R) ?_ h3⟩
  · intro x hx
    rw [lap_add_at (hd.contDiffAt (isClosed_closure.isOpen_compl.mem_nhds hx))
        h1.contDiffAt,Pi.add_apply,Complex.ofReal_one,one_pow,one_mul]
    have h := balance x hx
    have k := h2 x
    linear_combination h - k
  · intro x hx
    have he : x ∉ tsupport w := fun h => by
      have := hR h
      rw [Metric.mem_closedBall,dist_zero_right] at this
      exact hx.not_ge this
    rw [Pi.add_apply,image_eq_zero_of_notMem_tsupport he,zero_add]

end Rotating
#print axioms Rotating.physical_splice