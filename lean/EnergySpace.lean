import EnergyTotal

/-! The completion in question is the graph closure of the zero-extended
smooth compactly supported functions, with two distributional derivatives. -/
noncomputable section
namespace Rotating.Energy
open MeasureTheory Metric Filter Topology Set SchwartzMap
open scoped RealInnerProductSpace

abbrev Bundle := PiLp 2 (fun _ : Option (Fin 2) => Square)
def channel : Option (Fin 2) → Smooth →L[ℝ] Square
  | none => value
  | some i => grad i

def graph : Smooth →ₗ[ℝ] Bundle where
  toFun f := WithLp.toLp 2 (fun i => channel i f)
  map_add' f g := by
    apply PiLp.ext
    intro i
    exact map_add (channel i) f g
  map_smul' c f := by
    apply PiLp.ext
    intro i
    exact map_smul (channel i) c f

def denseGraph (Ω : Set Plane) : Submodule ℝ Bundle where
  carrier := {v | ∃ f : Smooth, tsupport f ⊆ Ω ∧ graph f = v}
  zero_mem' := ⟨0,by change tsupport (0 : Plane → ℂ) ⊆ Ω; simp,map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨f+g,(tsupport_add f g).trans (union_subset hf hg), map_add _ _ _⟩
  smul_mem' := by
    rintro c _ ⟨f,hf,rfl⟩
    exact ⟨c • f,(tsupport_smul_subset_right (fun _ => c) f).trans hf,map_smul _ _ _⟩

def space (Ω : Set Plane) := (denseGraph Ω).topologicalClosure
abbrev H (Ω : Set Plane) := ↥(space Ω)
variable (Ω : Set Plane)

instance : CompleteSpace (H Ω) :=
  (denseGraph Ω).isClosed_topologicalClosure.completeSpace_coe

def restrictValue : H Ω →L[ℝ] Square :=
  (PiLp.proj 2 (fun _ : Option (Fin 2) => Square) none).comp (space Ω).subtypeL

def derivative (i : Fin 2) : H Ω →L[ℝ] Square :=
  (PiLp.proj 2 (fun _ : Option (Fin 2) => Square) (some i)).comp (space Ω).subtypeL

theorem rellich (hΩ : Bornology.IsBounded Ω) :
    IsCompactOperator (restrictValue Ω) := by
  let A := {f : Smooth | tsupport f ⊆ Ω ∧ ‖graph f‖ ≤ 2}
  have hn (f) (hf : f ∈ A) (i) : ‖channel i f‖ ≤ 2 :=
    (PiLp.norm_apply_le (graph f) i).trans hf.2
  have ht := smooth_total hΩ.isCompact_closure A
    (fun _ hf => hf.1.trans subset_closure) (fun f hf => hn f hf none)
    (fun f hf i => hn f hf (some i))
  apply (isCompactOperator_iff_image_closedBall_subset_compact
    (restrictValue Ω).toLinearMap one_pos).mpr
  refine ⟨closure (value '' A),(totallyBounded_closure.mpr ht).isCompact_of_isClosed
    isClosed_closure,?_⟩
  rintro _ ⟨u,hu,rfl⟩
  rw [mem_closedBall,dist_zero_right] at hu
  have hu' : u.val ∈ closure (denseGraph Ω : Set Bundle) := u.property
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨w,⟨f,hf,rfl⟩,hw⟩ := Metric.mem_closure_iff.mp hu' (min ε 1) (by positivity)
  have h1 : ‖graph f‖ ≤ 2 := by
    have hv : ‖u.val‖ ≤ 1 := hu
    have he := dist_triangle (0 : Bundle) u.val (graph f)
    rw [dist_zero_left,dist_zero_left] at he
    linarith [(lt_min_iff.mp hw).2]
  refine ⟨value f,⟨f,⟨hf,h1⟩,rfl⟩,?_⟩
  rw [dist_eq_norm] at hw ⊢
  exact (PiLp.norm_apply_le (u.val - graph f) none).trans_lt (lt_min_iff.mp hw).1

end Rotating.Energy
#print axioms Rotating.Energy.rellich
