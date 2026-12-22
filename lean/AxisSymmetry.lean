import Research
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section
namespace Rotating
open Filter Topology MeasureTheory
open scoped RealInnerProductSpace InnerProductSpace
open Submodule
variable {n : ℕ} {x y : Point (n+1)}

theorem transverse_sq (x : Point (n+1)) :
    ‖x‖^2 = (x 0)^2 + ‖transverse x‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ,EuclideanSpace.real_norm_sq_eq]
  rfl

def SameRing (x y : Point (n+1)) : Prop := x 0 = y 0 ∧ ‖transverse x‖ = ‖transverse y‖

theorem ring_isometry (h : SameRing x y) :
    ∃ e : Point (n+1) ≃ₗᵢ[ℝ] Point (n+1), e x = y ∧ ∀ z, SameRing z (e z) := by
  have hn : ‖x‖ = ‖y‖ := by
    have he : ‖x‖^2 = ‖y‖^2 := by rw [transverse_sq x,transverse_sq y,h.1,h.2]
    nlinarith [norm_nonneg x,norm_nonneg y]
  let b : Point (n+1) := EuclideanSpace.single 0 1
  let e := (ℝ ∙ (x-y))ᗮ.reflection
  have hb : e b = b := by
    apply Submodule.reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [b,EuclideanSpace.inner_single_right,h.1]
  refine ⟨e,Submodule.reflection_sub hn,fun z => ?_⟩
  have h0 : z 0 = e z 0 := by
    have he := e.inner_map_map z b
    rw [hb] at he
    simpa [b,EuclideanSpace.inner_single_right] using he.symm
  have he := congrArg (fun r : ℝ => r^2) (e.norm_map z)
  change ‖e z‖^2 = ‖z‖^2 at he
  rw [transverse_sq (e z),transverse_sq z,h0] at he
  exact ⟨h0,by nlinarith [norm_nonneg (transverse z),norm_nonneg (transverse (e z))]⟩

theorem free_invariant {f : Wave (n+1)} (hf : ∀ a b, SameRing a b → f a = f b)
    (h : SameRing x y) : freeField f x = freeField f y := by
  obtain ⟨e,he,hz⟩ := ring_isometry h
  rw [field_eq,field_eq,← he]
  let F := fun t => f t * green (n+1) ‖e x-t‖
  have hi : (∫ z, F (e z)) = ∫ z, F z :=
    e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding F
  rw [← hi]
  apply integral_congr_ae
  filter_upwards with z
  simp only [F,← map_sub,e.norm_map,hf z (e z) (hz z)]

end Rotating
#print axioms Rotating.free_invariant
