import MotionWindow
noncomputable section
namespace Rotating.Energy.Motion
open Set Filter Topology Metric MeasureTheory
open Coordinates Pull
set_option maxHeartbeats 330000
set_option synthInstance.maxHeartbeats 60000
set_option synthInstance.maxSize 4096
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {A S : ℝ}

structure Frame (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] (A S : ℝ) where
  field : Plane → P →L[ℝ] Plane
  diff : ContDiff ℝ 1 field
  fixed : ∀ x, A ≤ ‖x‖ → field x = 0
  pos : 0 < S
  large : A < S

namespace Frame
variable (b : Frame P A S)

def sample : C(Window S,P →L[ℝ] Plane) :=
  ⟨fun x => b.field x, b.diff.continuous.comp continuous_subtype_val⟩

def line (j : Fin 2) : C(Window S,P →L[ℝ] Plane) :=
  ⟨fun x => fderiv ℝ b.field x.val (axis j),
    ((b.diff.continuous_fderiv one_ne_zero).comp continuous_subtype_val).clm_apply continuous_const⟩

def project := clamp b.pos

def value (p : P) (i : Fin 2) : C(Window S,ℝ) :=
  (⟨fun x => x.val i,by fun_prop⟩ : C(Window S,ℝ)) + observe b.sample i p

def slope (i j : Fin 2) : P →L[ℝ] Coef :=
  (Incident.embed b.project).comp (observe (b.line j) i)

def matrix (p : P) : MatrixField := fun i j => b.slope i j p

theorem matrix_zero : b.matrix 0 = 0 := by
  funext i j
  exact map_zero _

theorem coord (p : P) (i : Fin 2) {x : Plane} (hx : ‖x‖ ≤ S) :
    b.value p i (b.project x) = (x + b.field x p) i := by
  change (clamp b.pos x).val i + b.field (clamp b.pos x).val p i = _
  rw [clamp_in b.pos hx]
  rfl

theorem beyond {x : Plane} (hx : A < ‖x‖) : fderiv ℝ b.field x = 0 := by
  have h : b.field =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    exact b.fixed y (le_of_lt hy)
  rw [h.fderiv_eq,fderiv_const_apply]

theorem matrix_ae (p : P) (i j : Fin 2) :
    ∀ᵐ x : Plane, b.matrix p i j x = (fderiv ℝ b.field x (axis j)) p i := by
  filter_upwards [Incident.coord_ae b.project (observe (b.line j) i p)] with x hx
  refine hx.trans ?_
  change fderiv ℝ b.field (clamp b.pos x).val (axis j) p i = _
  by_cases he : ‖x‖ ≤ S
  · rw [clamp_in b.pos he]
  have h := b.large.trans (not_le.mp he)
  have h' : A < ‖(clamp b.pos x).val‖ := by
    rw [clamp_norm]; exact lt_min b.large h
  rw [b.beyond h,b.beyond h']

theorem mat_eq {F : Plane ≃ₜ Plane} {p : P} (he : ∀ x, F x = x + b.field x p)
    (x : Plane) (i j : Fin 2) :
    mat F x i j = axis j i + (fderiv ℝ b.field x (axis j)) p i := by
  have hd := (hasFDerivAt_id (𝕜 := ℝ) x).add (evaluate b.diff p x)
  rw [mat,show (F : Plane → Plane) = (id + fun x => b.field x p) from funext he,hd.fderiv]
  rfl

theorem aligned {F : Plane ≃ₜ Plane} {p : P} (he : ∀ x, F x = x + b.field x p) :
    Aligned F (b.matrix p) := by
  filter_upwards [b.matrix_ae p 0 0,b.matrix_ae p 0 1,
    b.matrix_ae p 1 0,b.matrix_ae p 1 1] with x h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄]
  simp [b.mat_eq he,axis]

theorem interior {m : Mask} (hm : ∀ x ∈ tsupport m.a, A < ‖x‖) (p : P) :
    m.interiorDeformation (b.matrix p) := by
  intro i j
  filter_upwards [b.matrix_ae p i j] with x h
  intro hx
  rw [h,b.beyond (hm _ hx)]
  rfl

end Frame
end Rotating.Energy.Motion
#print axioms Rotating.Energy.Motion.Frame.coord
#print axioms Rotating.Energy.Motion.Frame.aligned
#print axioms Rotating.Energy.Motion.Frame.interior
