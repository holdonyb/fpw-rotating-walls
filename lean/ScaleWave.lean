import ScaleFar
import ScaleGeometry

noncomputable section
namespace Rotating
open Set Submodule
open scoped RealInnerProductSpace InnerProductSpace
variable {n : ℕ} {k : ℝ} {D E : Set (Point n)} {d a : Point n} {s F : Wave n}

theorem solves_pull (hk : 0 < k) (O : Ortho n) (ho : O d = a)
    (h : solves 1 a D s F) :
    solves k d (changeFrame hk O ⁻¹' D) (s ∘ dilation k O) (scaleFar O k F) := by
  let L := changeFrame hk O
  have ht : total k d (s ∘ dilation k O) = total 1 a s ∘ dilation k O := by
    funext x
    have he : inner ℝ a (dilation k O x) = k * inner ℝ d x := by
      rw [← ho]
      change inner ℝ (O d) (k • O x) = _
      rw [real_inner_smul_right,O.inner_map_map]
    simp [total,he]
  have hf : L ⁻¹' frontier D = frontier (L ⁻¹' D) := L.toHomeomorph.preimage_frontier D
  have hc : L ⁻¹' closure D = closure (L ⁻¹' D) := L.toHomeomorph.preimage_closure D
  obtain ⟨hb,hz,hs,hp,hout,hfar⟩ := h
  unfold solves
  rw [ht]
  refine ⟨hb.comp (dilation k O).continuous.continuousOn (fun _ hx => hx),?_,?_,?_,
    outgoing_dilate O hk hout,far_dilate O hk hfar⟩
  · intro x hx
    exact hz (L x) (show x ∈ L ⁻¹' frontier D by rwa [hf])
  · exact hs.comp (dilation k O).contDiff.contDiffOn
      (fun x hx => show x ∈ (L ⁻¹' closure D)ᶜ by rwa [hc])
  · intro x hx
    have hy : dilation k O x ∈ (closure D)ᶜ :=
      show x ∈ (L ⁻¹' closure D)ᶜ by rwa [hc]
    rw [lap_dilate k O (hs.contDiffAt (isClosed_closure.isOpen_compl.mem_nhds hy)),
      Function.comp_apply,← mul_add]
    have h0 := hp _ hy
    rw [Complex.ofReal_one,one_pow,one_mul] at h0
    rw [h0,mul_zero]

theorem collision_pull (hk : 0 < k) (hd : ‖d‖ = 1) (ha : ‖a‖ = 1)
    (h : collision 1 a) : collision k d := by
  let O := (ℝ ∙ (d-a))ᗮ.reflection
  have ho : O d = a := reflection_sub (hd.trans ha.symm)
  let L := changeFrame hk O
  have hc (s : Set (Point n)) : L ⁻¹' closure s = closure (L ⁻¹' s) :=
    L.toHomeomorph.preimage_closure s
  have ne {s : Set (Point n)} (hn : s.Nonempty) : (L ⁻¹' s).Nonempty := by
    obtain ⟨x,hx⟩ := hn
    obtain ⟨y,rfl⟩ := L.surjective x
    exact ⟨y,hx⟩
  obtain ⟨A,B,u,G,hA,hB,hnA,hnB,hab,hab',h1,h2⟩ := h
  exact ⟨L ⁻¹' A,L ⁻¹' B,_,_,admissible_pull L hA,admissible_pull L hB,
    ne hnA,ne hnB,strict_pull L hab,by rw [← hc,← hc];exact strict_pull L hab',
    solves_pull hk O ho h1,solves_pull hk O ho h2⟩

def axialDirection {m : ℕ} (hm : 3 ≤ m) : Point m :=
  EuclideanSpace.single ⟨0,by omega⟩ 1

theorem unit_axis_iff : answer ↔ ∀ m : ℕ, ∀ hm : 3 ≤ m, collision 1 (axialDirection hm) := by
  constructor
  · intro h m hm
    exact h m hm 1 one_pos _ (by simp [axialDirection])
  · intro h m hm k hk d hd
    exact collision_pull hk hd (by simp [axialDirection]) (h m hm)

end Rotating
#print axioms Rotating.unit_axis_iff
