import DiskInverse

noncomputable section
namespace Rotating.Energy
open MeasureTheory Set Metric Weak Filter Topology Shell
open scoped RealInnerProductSpace
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

variable {Ω : Set Plane}

def ofSmooth (f : Smooth) (hf : tsupport f ⊆ Ω) : H Ω :=
  ⟨graph f,subset_closure (s := (denseGraph Ω : Set Bundle)) ⟨f,hf,rfl⟩⟩

theorem graph_induction {p : H Ω → Prop} (h : IsClosed {x | p x})
    (hd : ∀ f : Smooth, ∀ hf : tsupport f ⊆ Ω, p (ofSmooth f hf)) (u : H Ω) : p u := by
  have hu : u.val ∈ closure (denseGraph Ω : Set Bundle) := u.property
  change u ∈ {x | p x}
  rw [← h.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨_,⟨f,hf,rfl⟩,ht⟩ := Metric.mem_closure_iff.mp hu ε hε
  exact ⟨ofSmooth f hf,hd f hf,ht⟩

/-- Only smooth compactly supported data require an actual free
convolution. Transfer to the inner ring then extends by continuity. -/
theorem disk_observation {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {b : ℝ} (L : Disk ≃L[ℝ] Dual Disk) (hL : ∀ u, L u = operator b u)
    (F : H Ω →L[ℝ] Dual Disk) (readDisk : Disk →L[ℝ] Z)
    (readRing : H Ω →L[ℝ] Z)
    (smooth : ∀ f : Smooth, ∀ hf : tsupport f ⊆ Ω, ∃ v : Disk,
      operator b v = F (ofSmooth f hf) ∧ readDisk v = readRing (ofSmooth f hf)) :
    ∀ u : H Ω, ∀ v : Disk, operator b v = F u → readRing u = readDisk v := by
  have he (u : H Ω) : readDisk (L.symm (F u)) = readRing u := by
    refine graph_induction (p := fun w => readDisk (L.symm (F w)) = readRing w)
      (isClosed_eq (by fun_prop) readRing.continuous) ?_ u
    intro f hf
    obtain ⟨w,hw,h⟩ := smooth f hf
    rw [← hw,← hL w,L.symm_apply_apply]
    exact h
  intro u v h
  rw [← he u,← h,← hL v,L.symm_apply_apply]


/-- The smooth disk identities and a weak test on the annulus suffice.
The restriction to Z is bounded only in the energy norm.
No bounded point evaluation on H¹ is used. -/
theorem cancel {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {b : ℝ} (L : Disk ≃L[ℝ] Dual Disk) (hL : ∀ u, L u = operator b u)
    (r : Annuli) (χ : Coeff r.Outer)
    (F : H Ω →L[ℝ] Dual Disk) (readDisk : Disk →L[ℝ] Z)
    (j : C(r.Inner,ℂ) →L[ℝ] Z) (hj : Function.Injective j)
    (smooth : ∀ f : Smooth, ∀ hf : tsupport f ⊆ Ω, ∃ v : Disk,
      operator b v = F (ofSmooth f hf) ∧ readDisk v =
        j (-returnMap (comm χ (outward Ω r)) (flat r.bands) (ofSmooth f hf)))
    (u : H Ω) (v : Disk) (hv : operator b v = F u) (hz : readDisk v = 0) :
    ∀ z : r.Inner, (∫ y, green 2 ‖z.val-y.val‖ * comm χ (outward Ω r) u y
         ∂area (annulus r.c r.d)) = 0 := by
  let A := returnMap (comm χ (outward Ω r)) (flat r.bands)
  have h := disk_observation L hL F readDisk (j.comp (-A)) smooth u v hv
  have ht : j (-A u) = j 0 := h.trans (hz.trans (map_zero j).symm)
  have ha : A u = 0 := neg_eq_zero.mp (hj ht)
  intro z
  exact neg_eq_zero.mp (show A u z = 0 by rw [ha]; rfl)


theorem inject_area (K : Set Plane) [CompactSpace K] (hk : IsCompact K)
    (reg : K ⊆ closure (interior K)) :
    ∃ j : C(K,ℂ) →L[ℝ] Lp ℂ 1 (area K), Function.Injective j := by
  have ht : MeasurableEmbedding (Subtype.val : K → Plane) :=
    MeasurableEmbedding.subtype_coe hk.measurableSet
  have h (A : Set K) (ha : MeasurableSet A) :
      area K A = volume (Subtype.val '' A) :=
    Measure.comap_apply _ ht.injective (fun _ hs => ht.measurableSet_image.mpr hs) _ ha
  letI : IsFiniteMeasure (area K) := by
    constructor
    rw [h univ MeasurableSet.univ,image_univ,Subtype.range_coe]
    exact hk.measure_lt_top
  letI : (area K).IsOpenPosMeasure := by
    constructor
    intro U hu hne
    rw [h U hu.measurableSet]
    obtain ⟨V,hv,rfl⟩ := isOpen_induced_iff.mp hu
    obtain ⟨x,hx⟩ := hne
    have hn : (V ∩ interior K).Nonempty :=
      (_root_.mem_closure_iff.mp (reg x.property)) V hv hx
    refine ne_of_gt ((hv.inter isOpen_interior).measure_pos volume hn |>.trans_le (measure_mono ?_))
    intro y hy
    exact ⟨⟨y,interior_subset hy.2⟩,hy.1,rfl⟩
  exact ⟨ContinuousMap.toLp 1 (area K) ℝ, ContinuousMap.toLp_injective (area K)⟩

theorem disk_area (r : Annuli) (h : r.a = 0) (h' : 0 < r.b) :
    ∃ j : C(r.Inner,ℂ) →L[ℝ] Lp ℂ 1 (area (annulus r.a r.b)), Function.Injective j := by
  apply inject_area _ (compact_annulus _ _)
  have he : annulus r.a r.b = closedBall (0 : Plane) r.b := by
    ext x
    simp [annulus,h,mem_closedBall,norm_nonneg]
  rw [he,interior_closedBall _ h'.ne',closure_ball _ h'.ne']

end Rotating.Energy
#print axioms Rotating.Energy.disk_observation
#print axioms Rotating.Energy.cancel
#print axioms Rotating.Energy.disk_area
