import ChartCoordinates
import TracePull
noncomputable section
namespace Rotating.Energy.Coordinates
open Set MeasureTheory Filter Topology Metric Mask
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096
variable {Ω Z : Set Plane} {w : Wave 2}

theorem gradient_ball (u : H Ω) (ho : IsOpen Z) (hw : ContDiffOn ℝ 1 w Z)
    (he : ⇑(restrictValue Ω u) =ᵐ[volume.restrict Z] w) (i : Fin 2) (x : Z) :
    ∃ U : Set Plane, IsOpen U ∧ x.val ∈ U ∧
      ∀ᵐ z, z ∈ U → derivative Ω i u z = partialD i w z := by
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp ho x x.property
  let c : ContDiffBump x.val := ⟨r/4,r/2,by linarith,by linarith⟩
  let k := down c
  have ht : tsupport k.a ⊆ Z := by
    change tsupport ⇑c ⊆ Z
    rw [ContDiffBump.tsupport_eq]
    exact (closedBall_subset_ball (show c.rOut < r from half_lt_self hr)).trans hb
  let G := k.a • w
  have hg : ContDiff ℝ 1 G := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ tsupport k.a
    · exact c.contDiff.contDiffAt.smul (hw.contDiffAt (ho.mem_nhds (ht hz)))
    apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport k.a).isOpen_compl.mem_nhds hz] with y hy
    change k.a y • w y = 0
    rw [image_eq_zero_of_notMem_tsupport hy,zero_smul]
  have hs : HasCompactSupport G := c.hasCompactSupport.smul_right
  obtain ⟨t,hv,hd⟩ := Approx.compact_graph isOpen_univ hg hs (subset_univ _)
  have eq : t = k.cut (V := univ) (subset_univ _) u := by
    apply value_injective
    rw [cut_val]
    apply Lp.ext
    filter_upwards [k.mul_val (restrictValue Ω u),hv,(ae_restrict_iff' ho.measurableSet).mp he]
      with y h1 h2 h3
    rw [h1,h2]
    change k.a y • w y = k.a y • restrictValue Ω u y
    by_cases hy : y ∈ tsupport k.a
    · rw [h3 (ht hy)]
    rw [image_eq_zero_of_notMem_tsupport hy,zero_smul,zero_smul]
  have hd' := hd i
  rw [eq,cut_grad] at hd'
  refine ⟨ball x.val c.rIn,isOpen_ball,mem_ball_self c.rIn_pos,?_⟩
  filter_upwards [hd',Lp.coeFn_add (multiply k.A (derivative Ω i u))
      (multiply (k.D i) (restrictValue Ω u)),k.mul_val (derivative Ω i u),
      k.mul_slope i (restrictValue Ω u)] with z hz h1 h2 h3 h'
  have hf : k.a =ᶠ[𝓝 z] fun _ => 1 := c.eventuallyEq_one_of_mem_ball h'
  have hG : G =ᶠ[𝓝 z] w := by
    filter_upwards [hf] with y hy
    change k.a y • w y = _
    rw [hy,one_smul]
  have hp : partialR i k.a z = 0 := by
    rw [partialR,hf.fderiv_eq,fderiv_const_apply]
    rfl
  rw [h1,Pi.add_apply,h2,h3,hp,zero_smul,add_zero,hf.eq_of_nhds,one_smul,
    partialD,hG.fderiv_eq] at hz
  exact hz

theorem gradient_on (u : H Ω) (ho : IsOpen Z) (hw : ContDiffOn ℝ 1 w Z)
    (he : ⇑(restrictValue Ω u) =ᵐ[volume.restrict Z] w) (i : Fin 2) :
    ∀ᵐ z, z ∈ Z → derivative Ω i u z = partialD i w z := by
  choose U hop hx hg using gradient_ball u ho hw he i
  obtain ⟨T,hT,cover⟩ := TopologicalSpace.isOpen_iUnion_countable U hop
  have ha : ∀ᵐ z, ∀ j ∈ T, z ∈ U j → derivative Ω i u z = partialD i w z :=
    (ae_ball_iff hT).mpr fun j _ => hg j
  filter_upwards [ha] with z ha' h'
  have hm : z ∈ ⋃ j ∈ T, U j := by rw [cover]; exact mem_iUnion.mpr ⟨⟨z,h'⟩,hx _⟩
  obtain ⟨j,hj,hz⟩ := mem_iUnion₂.mp hm
  exact ha' j hj hz

end Rotating.Energy.Coordinates
#print axioms Rotating.Energy.Coordinates.gradient_on
