import Revolution

noncomputable section
namespace Rotating.Solid
open Set Metric
variable {n : ℕ} {R : ℝ} {V W : Set (ℝ × ℝ)}

def Profiles (V : Set (ℝ × ℝ)) : Prop :=
  IsConnected (closure V)ᶜ ∧ ∃ m : ℕ, ∃ D : Fin m → Set (ℝ × ℝ), (⋃ i, D i) = V ∧
    (∀ i, Profile (D i)) ∧ ∀ i j, i ≠ j → Disjoint (closure (D i)) (closure (D j))

theorem Profiles.isOpen (hv : Profiles V) : IsOpen V := by
  obtain ⟨_,_,D,rfl,hD,_⟩ := hv
  exact isOpen_iUnion (fun i => (hD i).1)

theorem body_admissible (hn : 2 ≤ n) (h : Above R V) (hv : Profiles V) :
    admissible (body n R V) := by
  have ho := hv.isOpen
  obtain ⟨hc,m,D,rfl,hD,hd⟩ := hv
  have hp (i) : Above R (D i) := fun p e =>
    h p (closure_mono (subset_iUnion D i) e)
  refine ⟨?_,(ho.preimage (meridian_continuous R)).preimage (split n).continuous,
    m,fun i => body n R (D i),?_,fun i => body_component hn (hp i) (hD i),?_⟩
  · have e : (split n) ⁻¹' closure (revolved (Point n) R (⋃ i, D i)) =
        closure (body n R (⋃ i, D i)) := (split n).toHomeomorph.preimage_closure _
    rw [← e,← preimage_compl]
    exact (split n).toHomeomorph.isConnected_preimage.mpr (exterior_from_plane h (dim hn) hc)
  · simp only [body,revolved,preimage_iUnion]
  · intro i j hij
    rw [body_closure (hp i),body_closure (hp j)]
    exact Disjoint.preimage (split n) (Disjoint.preimage (meridian R) (hd i j hij))

theorem reach (hn : 2 ≤ n) {p : ℝ × ℝ} (hp : 0 < R + p.2) :
    ∃ x : Point (n+1), meridian R (split n x) = p := by
  obtain ⟨w,hw⟩ := (isConnected_sphere (dim hn) (0 : Point n) zero_le_one).nonempty
  obtain ⟨x,hx⟩ := (split n).surjective (liftRay R w p)
  exact ⟨x,by rw [hx,ray_section (mem_sphere_zero_iff_norm.mp hw) hp.le]⟩

theorem body_nonempty (hn : 2 ≤ n) (h : Above R V) (hv : V.Nonempty) :
    (body n R V).Nonempty := by
  obtain ⟨p,hp⟩ := hv
  obtain ⟨x,hx⟩ := reach hn (h p (subset_closure hp))
  exact ⟨x,show meridian R (split n x) ∈ V by rwa [hx]⟩

theorem body_strict (hn : 2 ≤ n) (h : Above R W) (hle : V ⊂ W) :
    body n R V ⊂ body n R W := by
  refine ⟨preimage_mono (preimage_mono hle.1),fun e => hle.2 ?_⟩
  intro p hp
  obtain ⟨x,hx⟩ := reach hn (h p (subset_closure hp))
  rw [← hx]
  exact e (show meridian R (split n x) ∈ W by rwa [hx])

theorem closures_strict (hn : 2 ≤ n) (h : Above R W) (hle : closure V ⊂ closure W) :
    closure (body n R V) ⊂ closure (body n R W) := by
  rw [body_closure (V := V) (fun p hp => h p (hle.1 hp)),body_closure h]
  exact body_strict hn (by unfold Above;rw [closure_closure];exact h) hle

end Rotating.Solid
#print axioms Rotating.Solid.body_admissible
#print axioms Rotating.Solid.closures_strict
