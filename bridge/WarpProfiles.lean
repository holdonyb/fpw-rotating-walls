import WarpProfile
noncomputable section
namespace Rotating.Shape
open Set Filter Topology Metric FPW FPW.ModeBanach FPW.CenterParameters
open Energy Energy.Meridian Energy.PlaneTransfer Energy.ProfileCut
open scoped Real
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 76000
set_option synthInstance.maxSize 4096

namespace Layout
variable (l : Layout)

open Solid
variable {r R : ℝ} {u : Space} {q : Params}

theorem profile_eq (q : Params) (r : ℝ) :
    l.profile q r = ⋃ i, l.piece q r i := by
  rw [profile,body_eq,preimage_iUnion];rfl

theorem profile_sep (q : Params) (hr : 0 < r) (ha : r ≤ A)
    (i j : l.Index) (hne : i ≠ j) :
    Disjoint (closure (l.piece q r i)) (closure (l.piece q r j)) := by
  change Disjoint (closure (axes.toHomeomorph ⁻¹' l.disk q r i))
    (closure (axes.toHomeomorph ⁻¹' l.disk q r j))
  rw [← axes.toHomeomorph.preimage_closure,← axes.toHomeomorph.preimage_closure]
  exact (l.disk_sep q hr ha i j hne).preimage _

theorem profiles (hu : Valid (center u)) (hr : 0 < r) (ha : r ≤ A)
    (w : ℝ → ℂ) (hw : Orbits.Regular w)
    (he : place (center u) ∘ circleMap 0 r = E ∘ w) :
    Profiles (l.profile (center u) r) := by
  have hs (i : l.Index) : SmoothDisk (l.piece (center u) r i) := by
    cases i with
    | some j => exact l.micro_smooth hu hr j
    | none =>
      apply l.piece_smooth hu hr none 0 _ hw
      rw [l.border _ hr]
      change range (place (center u) ∘ circleMap 0 r) = _
      rw [he]
      simp only [zero_add,Function.comp_def]
  let f := (Fintype.equivFin l.Index).symm
  rw [profile_eq,← f.surjective.iUnion_comp]
  apply profiles_of_disks
  · exact fun i => hs _
  exact fun i j hij => l.profile_sep _ hr ha _ _ (f.injective.ne hij)

theorem both_profiles (hu : Valid (center u)) (hw : Orbits.Walls L s u) :
    Profiles (l.profile (center u) a) ∧ Profiles (l.profile (center u) b) :=
  ⟨l.profiles hu ha (hab.le.trans hbA) _ (hw 0 (left_mem_Icc.mpr hT.le) a ha)
      (place_inner hu),
    l.profiles hu hb hbA _ (hw L ⟨hL.le,by linarith [hL]⟩ b hb) (place_outer hu)⟩

theorem eq_closure (q : Params) (r : ℝ) :
    closure (l.profile q r) = axes ⁻¹' closure (l.body q r) :=
  (axes.toHomeomorph.preimage_closure _).symm

theorem prof_above (q : Params) (hR : l.stage.B < R) : Above R (l.profile q b) := by
  intro p hp
  rw [eq_closure] at hp
  have hi := mem_closedBall_zero_iff.mp (l.body_bound q hb hbA hp)
  have h := PiLp.norm_apply_le (axes p) 1
  rw [axes_xy,Energy.Meridian.right,Real.norm_eq_abs] at h
  rw [axes_xy] at hi
  linarith [neg_le_abs p.2]

theorem prof_strict (q : Params) :
    l.profile q a ⊂ l.profile q b ∧ closure (l.profile q a) ⊂ closure (l.profile q b) := by
  obtain ⟨y,hy,hn⟩ := l.extra_point q
  obtain ⟨z,rfl⟩ := axes.surjective y
  rw [eq_closure,eq_closure]
  exact ⟨⟨preimage_mono (l.included q),fun h => hn (subset_closure
    (show axes z ∈ l.body q a from @h z hy))⟩,
    ⟨preimage_mono (closure_mono (l.included q)),fun h => hn (@h z (subset_closure hy))⟩⟩

theorem prof_ne (q : Params) : (l.profile q a).Nonempty := by
  obtain ⟨y,hy⟩ := l.inner_nonempty q
  obtain ⟨z,rfl⟩ := axes.surjective y
  exact ⟨z,hy⟩

end Layout
end Rotating.Shape
#print axioms Rotating.Shape.Layout.both_profiles
#print axioms Rotating.Shape.Layout.prof_above
#print axioms Rotating.Shape.Layout.prof_strict
