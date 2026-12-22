import WallExtension

noncomputable section
namespace Rotating.Circle
open Set Filter Topology FPW
open scoped Real
set_option maxHeartbeats 1000000

theorem compact_chart {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {K : Set X} {P : X → Y} {D : Set Y} {y : Y} {f : Y → ℂ} (hk : IsCompact K)
    (hc : ContinuousOn P K) (hu : ContinuousOn (f ∘ P) K)
    (h : ∀ᶠ z in 𝓝[D] y, z ∈ P '' K) :
    ContinuousWithinAt f D y := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hk
  intro B hB
  obtain ⟨A,hA,ho,hy⟩ := _root_.mem_nhds_iff.mp hB
  let bad := (K.restrict (f ∘ P)) ⁻¹' Aᶜ
  have hbad : IsClosed bad := ho.isClosed_compl.preimage hu.restrict
  have hcl := hc.restrict.isClosedMap bad hbad
  have hm : y ∈ (K.restrict P '' bad)ᶜ := by
    rintro ⟨x,hx,rfl⟩
    exact hx hy
  change ∀ᶠ z in 𝓝[D] y, f z ∈ B
  filter_upwards [h,mem_nhdsWithin_of_mem_nhds (hcl.isOpen_compl.mem_nhds hm)] with z hz hz'
  obtain ⟨x,hx,rfl⟩ := hz
  apply hA
  by_contra he
  exact hz' ⟨⟨x,hx⟩,he,rfl⟩

def rectangle (L : ℝ) : Set (ℝ × ℝ) := Icc 0 L ×ˢ Icc 0 (2*π)

theorem descend {L : ℝ} {Y : Type} [TopologicalSpace Y] [T2Space Y] {D : Set Y} {y : Y}
    {P : ℝ → ℝ → Y} {f : Y → ℂ}
    (hc : ContinuousOn (Function.uncurry P) (closedRegion L))
    (hp : ∀ x ∈ Icc 0 L, Function.Periodic (P x) (2*π))
    (hu : ContinuousOn (fun z : ℝ × ℝ => f (P z.1 z.2)) (closedRegion L))
    (h : ∀ᶠ z in 𝓝[D] y, ∃ x ∈ Icc 0 L, ∃ t, P x t = z) :
    ContinuousWithinAt f D y := by
  have hs : rectangle L ⊆ closedRegion L := Set.prod_mono (Subset.refl _) (subset_univ _)
  apply compact_chart (P := Function.uncurry P) (isCompact_Icc.prod isCompact_Icc)
    (hc.mono hs) (hu.mono hs)
  filter_upwards [h] with z hz
  obtain ⟨x,hx,t,rfl⟩ := hz
  letI : Fact (0 < (2:ℝ)*π) := ⟨by positivity⟩
  let s := AddCircle.equivIoc (2*π) 0 (t : AddCircle (2*π))
  have hs' : (s.val : AddCircle (2*π)) = t := AddCircle.coe_equivIoc
  refine ⟨(x,s.val),⟨hx,s.property.1.le,by simpa using s.property.2⟩,?_⟩
  exact ((hp x hx).lift_coe s.val).symm.trans
    ((congrArg (hp x hx).lift hs').trans ((hp x hx).lift_coe t))

end Rotating.Circle
#print axioms Rotating.Circle.descend
