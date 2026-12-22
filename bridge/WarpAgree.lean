import WarpCover
noncomputable section
namespace Rotating.Shape
open Set Filter Topology Metric FPW FPW.ModeBanach FPW.CenterParameters
open Energy Energy.Meridian Energy.PlaneTransfer Energy.ProfileCut
open scoped Real
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 76000
set_option synthInstance.maxSize 4096

open WarpCylinder

theorem open_inside {U V : Set Plane} (ho : IsOpen U) (hp : IsOpen V)
    (hc : IsPreconnected U) (he : frontier U = frontier V)
    (hu : (0:Plane) ∈ U) (hv : (0:Plane) ∈ V) : U ⊆ V := by
  have h : U ⊆ V ∪ (closure V)ᶜ := by
    intro x hx
    by_cases hy : x ∈ V
    · exact Or.inl hy
    refine Or.inr (fun h' => ?_)
    have hf : x ∈ frontier V := ⟨h',fun hi => hy (interior_subset hi)⟩
    rw [← he] at hf
    exact hf.2 (ho.interior_eq.symm ▸ hx)
  have hd : Disjoint V (closure V)ᶜ := disjoint_left.mpr fun _ hi hn => hn (subset_closure hi)
  exact (hc.subset_or_subset hp isClosed_closure.isOpen_compl hd h).resolve_right
    (fun ht => ht hu (subset_closure hv))

theorem same_disk {F G : ℂ ≃ₜ Plane} {r : ℝ} (hr : 0 < r) (hf : F 0 = 0) (hg : G 0 = 0)
    (hb : range (F ∘ circleMap 0 r) = range (G ∘ circleMap 0 r)) :
    F '' ball 0 r = G '' ball 0 r := by
  have hc := (isConnected_ball (x := (0:ℂ)) hr).isPreconnected
  have ho := F.isOpenMap _ (isOpen_ball (x := (0:ℂ)) (ε := r))
  have hp := G.isOpenMap _ (isOpen_ball (x := (0:ℂ)) (ε := r))
  have hu : (0:Plane) ∈ F '' ball 0 r := ⟨0,mem_ball_self hr,hf⟩
  have hv : (0:Plane) ∈ G '' ball 0 r := ⟨0,mem_ball_self hr,hg⟩
  have he : frontier (F '' ball 0 r) = frontier (G '' ball 0 r) := by
    rw [← F.image_frontier,← G.image_frontier,frontier_ball _ hr.ne']
    simpa only [range_comp,range_circleMap,abs_of_pos hr] using hb
  exact Subset.antisymm (open_inside ho hp (hc.image _ F.continuous.continuousOn) he hu hv)
    (open_inside hp ho (hc.image _ G.continuous.continuousOn) he.symm hv hu)

theorem round_circle (x t : ℝ) : roundPoint x t = circleMap 0 (a * Real.exp x) t := by
  rw [← central_spir,TraceReader.LogMap.spir,TraceReader.LogMap.unit_real,wallPhase,
    circleMap,Complex.ofReal_mul,Complex.ofReal_exp]

theorem inner_circle (t : ℝ) : roundPoint 0 t = circleMap 0 a t := by
  rw [round_circle,Real.exp_zero,mul_one]

theorem outer_circle (t : ℝ) : roundPoint L t = circleMap 0 b t := by
  rw [round_circle,gap_eq]

variable {u : Space} {t : ℝ}

theorem place_inner (hu : Valid (center u)) :
    place (center u) ∘ circleMap 0 a = E ∘ inner u := by
  funext θ
  rw [Function.comp_apply,← inner_circle,place_eq,hu.spec.1,
    act_plain _ (left_mem_Icc.mpr hT.le)]
  exact congrArg E (P_inner _ hL.le _ hs _)

theorem place_outer (hu : Valid (center u)) :
    place (center u) ∘ circleMap 0 b = E ∘ outer u := by
  funext θ
  rw [Function.comp_apply,← outer_circle,place_eq,hu.spec.1,
    act_plain _ (show L ∈ Icc 0 T from ⟨hL.le,by unfold T;linarith [hL]⟩)]
  exact congrArg E (P_outer _ _ hL.le gap_eq _ hs _)

theorem place_marked (hu : Valid (center u)) {φ : ℂ ≃ₜ ℂ} (hφ : Marked u φ) :
    place (center u) '' ball 0 a = E '' shapeDomain φ a := by
  have ha' : (φ.trans E.toHomeomorph) 0 = 0 := by change E (φ 0) = 0;rw [hφ.origin,map_zero]
  rw [shapeDomain,image_image]
  apply same_disk ha (place_zero hu) ha'
  rw [place_inner hu,← hφ.hi]
  rfl

theorem place_spin (hu : Valid (center u)) (hq : Valid ((rotate t u,t),0)) :
    place ((rotate t u,t),0) '' ball 0 a = place (center u) '' ball 0 a := by
  apply same_disk ha (place_zero hq) (place_zero hu)
  have he (θ : ℝ) :
      place ((rotate t u,t),0) (circleMap 0 a θ) = place (center u) (circleMap 0 a (θ-t)) := by
    have hx := left_mem_Icc.mpr hT.le
    rw [← inner_circle,← inner_circle,place_eq,place_eq,hq.spec.1,hu.spec.1,
      act_spin _ _ hx,act_plain _ hx]
  ext y
  constructor
  · rintro ⟨θ,rfl⟩
    exact ⟨θ-t,(he θ).symm⟩
  rintro ⟨θ,rfl⟩
  exact ⟨θ+t,by simp only [Function.comp_apply,he,add_sub_cancel_right]⟩

theorem place_slide (hu : Valid ((u,t),0)) {v : Plane} (hq : Valid ((u,t),v)) :
    place ((u,t),v) '' ball 0 a = place ((u,t),0) '' ball 0 a := by
  apply Set.EqOn.image_eq
  intro z hz
  rw [place_eq,place_eq,hq.spec.1,hu.spec.1,act_eq,act_eq,
    liftCut_zero ((mem_ball_zero_iff.mp hz).le.trans hab.le),zero_smul,zero_smul]

end Rotating.Shape
#print axioms Rotating.Shape.place_marked
#print axioms Rotating.Shape.place_spin
#print axioms Rotating.Shape.place_slide
