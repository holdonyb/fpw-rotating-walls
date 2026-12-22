import InteriorSmooth
noncomputable section
namespace Rotating.Energy.Interior
open Set Filter Topology MeasureTheory Metric
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096
variable {V : Set Plane} {u : Square}

theorem on_ball (ho : IsOpen V) (h : LocalEquation V u) (x : V) :
    ∃ (U : Set Plane) (g : Wave 2), IsOpen U ∧ x.val ∈ U ∧ U ⊆ V ∧
      ContDiff ℝ (↑(⊤:ℕ∞)) g ∧ ⇑u =ᵐ[volume.restrict U] g := by
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp ho x x.property
  let c : ContDiffBump x.val := ⟨r/4,r/2,by linarith,by linarith⟩
  have ht : tsupport ⇑c ⊆ V := by
    rw [ContDiffBump.tsupport_eq]
    exact (closedBall_subset_ball (show c.rOut < r from half_lt_self hr)).trans hb
  have hc : HasCompactSupport (Complex.ofRealCLM ∘ ⇑c) := c.hasCompactSupport.comp_left (map_zero _)
  let a : Smooth := hc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp c.contDiff)
  have ha : Inside V a := by
    refine ⟨hc,Subset.trans (closure_minimal ?_ (isClosed_tsupport ⇑c)) ht⟩
    intro z hz
    by_contra hn
    apply hz
    change (c z : ℂ) = 0
    rw [image_eq_zero_of_notMem_tsupport hn,Complex.ofReal_zero]
  obtain ⟨g,hg,he⟩ := local_smooth h ha
  refine ⟨ball x.val c.rIn,g,isOpen_ball,mem_ball_self c.rIn_pos,
    (ball_subset_ball (show c.rIn ≤ r by dsimp [c]; linarith)).trans hb,hg,?_⟩
  filter_upwards [ae_restrict_of_ae he,ae_restrict_mem measurableSet_ball] with z hz h'
  change (c z : ℂ) * u z = g z at hz
  simpa [c.one_of_mem_closedBall (ball_subset_closedBall h')] using hz

theorem representative (ho : IsOpen V) (h : LocalEquation V u) :
    ∃ f : Wave 2, ContDiffOn ℝ (↑(⊤:ℕ∞)) f V ∧ ⇑u =ᵐ[volume.restrict V] f := by
  classical
  choose U g hop hx hs hg he using on_ball ho h
  let f : Wave 2 := fun x => if h : x ∈ V then g ⟨x,h⟩ x else 0
  have eq (i : V) : EqOn f (g i) (U i) := by
    intro x hxi
    let j : V := ⟨x,hs i hxi⟩
    have h1 : g j =ᵐ[volume.restrict (U j ∩ U i)] g i :=
      EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset inter_subset_left (he j).symm)
        (ae_restrict_of_ae_restrict_of_subset inter_subset_right (he i))
    rw [show f x = g j x from dif_pos j.property]
    exact Measure.eqOn_open_of_ae_eq h1 ((hop j).inter (hop i))
      (hg j).continuous.continuousOn (hg i).continuous.continuousOn ⟨hx j,hxi⟩
  refine ⟨f,?_,?_⟩
  · intro x h'
    let i : V := ⟨x,h'⟩
    have hf : f =ᶠ[𝓝 x] g i := mem_of_superset ((hop i).mem_nhds (hx i)) fun _ h0 => eq i h0
    exact ((hg i).contDiffAt.congr_of_eventuallyEq hf).contDiffWithinAt
  obtain ⟨T,hT,cover⟩ := TopologicalSpace.isOpen_iUnion_countable U hop
  have ha : ∀ᵐ x, ∀ i ∈ T, x ∈ U i → u x = g i x :=
    (ae_ball_iff hT).mpr fun i _ => (ae_restrict_iff' (hop i).measurableSet).mp (he i)
  apply (ae_restrict_iff' ho.measurableSet).mpr
  filter_upwards [ha] with x ha' h'
  have hm : x ∈ ⋃ i ∈ T, U i := by rw [cover]; exact mem_iUnion.mpr ⟨⟨x,h'⟩,hx _⟩
  obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp hm
  exact (ha' i hi hxi).trans (eq i hxi).symm

end Rotating.Energy.Interior
#print axioms Rotating.Energy.Interior.representative
