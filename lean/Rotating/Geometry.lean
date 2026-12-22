import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Tactic.Linarith

/-! The meridian projection, in product coordinates. -/
noncomputable section
namespace Rotating
open Metric Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def meridian (R : ℝ) (z : ℝ × E) : ℝ × ℝ := (z.1, ‖z.2‖ - R)

def revolved (E : Type*) [NormedAddCommGroup E] (R : ℝ) (V : Set (ℝ × ℝ)) :
    Set (ℝ × E) := meridian R ⁻¹' V

variable {R : ℝ} {V W : Set (ℝ × ℝ)}
omit [NormedSpace ℝ E] in
theorem meridian_continuous (R : ℝ) : Continuous (meridian (E := E) R) :=
  continuous_fst.prodMk (continuous_snd.norm.sub continuous_const)

omit [NormedSpace ℝ E] in
theorem separated (R : ℝ) (h : Disjoint (closure V) (closure W)) :
    Disjoint (closure (revolved E R V)) (closure (revolved E R W)) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hc := meridian_continuous (E := E) R
  exact Set.disjoint_left.mp h
    (closure_minimal (preimage_mono subset_closure) (isClosed_closure.preimage hc) hx)
    (closure_minimal (preimage_mono subset_closure) (isClosed_closure.preimage hc) hy)

omit [NormedSpace ℝ E] in
theorem radial_pos (z : revolved E R V) (h : ∀ p ∈ V, 0 < R + p.2) :
    0 < ‖z.val.2‖ := by
  have ht := h (meridian R z.val) z.property
  simpa [meridian] using ht

def rotationHomeo (h : ∀ p ∈ V, 0 < R + p.2) :
    (V × sphere (0 : E) 1) ≃ₜ revolved E R V where
  toFun x := ⟨(x.1.val.1,(R + x.1.val.2) • x.2.val),by
    have hn := mem_sphere_zero_iff_norm.mp x.2.property
    simp [revolved,meridian,norm_smul,abs_of_pos (h _ x.1.property),hn,x.1.property]⟩
  invFun z := ⟨⟨meridian R z.val,z.property⟩,
    ⟨‖z.val.2‖⁻¹ • z.val.2,by simp [norm_smul,(radial_pos z h).ne']⟩⟩
  left_inv := by
    intro x
    have hn := mem_sphere_zero_iff_norm.mp x.2.property
    have hp := h _ x.1.property
    apply Prod.ext
    · apply Subtype.ext
      simp [meridian,norm_smul,abs_of_pos hp,hn]
    · apply Subtype.ext
      simp [norm_smul,abs_of_pos hp,hn,inv_smul_smul₀ hp.ne']
  right_inv := by
    intro z
    apply Subtype.ext
    simp [meridian,smul_inv_smul₀ (radial_pos z h).ne']
  continuous_toFun := by fun_prop
  continuous_invFun := by
    unfold meridian
    fun_prop (disch := intro z; exact (radial_pos z h).ne')

end Rotating

