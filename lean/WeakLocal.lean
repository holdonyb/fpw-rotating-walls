import MeridianProblem
noncomputable section
namespace Rotating.Energy.Meridian
open Set MeasureTheory Filter Topology Shell Weak Metric Mask SchwartzMap
open scoped RealInnerProductSpace
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096
variable {V K Ω : Set Plane} {x : Plane}

theorem test_support (f : Smooth) : tsupport (Ptest f) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro z hz
  by_contra h
  have hh := zero_away h
  apply hz
  rw [Ptest_apply,nearby_lap hh,hh.eq_of_nhds]
  simp [lap]

theorem symmetry (g f : Smooth) : ⟪value (Ptest f),value g⟫ = ⟪value (Ptest g),value f⟫ := by
  have he (u v : H univ) : helm univ u v = helm univ v u := by
    rw [helm_apply,helm_apply]
    simp_rw [real_inner_comm (restrictValue univ v)]
    exact congrArg (· - _) (Finset.sum_congr rfl (fun _ _ => real_inner_comm _ _))
  have h := he (ofSmooth f (subset_univ _)) (ofSmooth g (subset_univ _))
  rw [smooth_weak,smooth_weak] at h
  exact h

theorem test_local {u v : Square} (h : u =ᵐ[volume.restrict V] v) (hv : MeasurableSet V)
    {f : Smooth} (hf : tsupport f ⊆ V) : ⟪value f,u⟫ = ⟪value f,v⟫ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(ae_restrict_iff' hv).mp h,value_ae f] with z hz he
  by_cases hm : z ∈ V
  · rw [hz hm]
  rw [he,image_eq_zero_of_notMem_tsupport (mt (@hf z) hm),inner_zero_left,inner_zero_left]

theorem test_zero (u : Square) (h : ∀ f : Smooth, tsupport f ⊆ V → ⟪u,value f⟫ = 0)
    (k : Mask) (hk : tsupport k.a ⊆ V) : multiply k.A u = 0 := by
  have hd : DenseRange value := denseRange_toLpCLM ENNReal.ofNat_ne_top
  have hall : ∀ g : Square, ⟪multiply k.A u,g⟫ = 0 := by
    intro g
    refine hd.induction_on g (p := fun z => ⟪multiply k.A u,z⟫ = 0)
      (isClosed_eq (by fun_prop) continuous_const) ?_
    intro f
    rw [symmetric,← k.act_value]
    exact h _ (k.acts_on (inter_subset_right.trans hk) f (subset_univ _))
  exact inner_self_eq_zero.mp (hall _)

theorem source_pair (m : Mask) (hk : IsCompact K) [CompactSpace K] (ha : m.Away K)
    (g : Smooth) (w : C(K,ℂ)) (hw : ∀ z : K, w z = g z.val) (f : Smooth) (hf : tsupport f ⊆ Ω) :
    weakSource (m.adj K) (tests Ω hk) w (ofSmooth f hf) = ⟪value (m.source g),value f⟫ := by
  have e := m.adjoint_load hk ha (subset_univ _) g w hw (ofSmooth f (subset_univ _))
  rw [m.smooth_bracket (subset_univ _) (subset_univ _)] at e
  exact e.symm

theorem local_copy (ho : IsOpen V) (hx : x ∈ V) {w : Wave 2}
    (hw : ContDiffOn ℝ (↑(⊤:ℕ∞)) w V) :
    ∃ f : Smooth, ⇑f =ᶠ[𝓝 x] w := by
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp ho x hx
  let c : ContDiffBump x := ⟨r/4,r/2,by linarith,by linarith⟩
  have ht : tsupport ⇑c ⊆ V := by
    rw [ContDiffBump.tsupport_eq]
    exact (closedBall_subset_ball (show c.rOut < r from half_lt_self hr)).trans hb
  let g := (c : Plane → ℝ) • w
  have hc : ContDiff ℝ (↑(⊤:ℕ∞)) g := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ tsupport ⇑c
    · exact c.contDiff.contDiffAt.smul (hw.contDiffAt (ho.mem_nhds (ht hz)))
    apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport ⇑c).isOpen_compl.mem_nhds hz] with y hy
    change c y • w y = 0
    rw [image_eq_zero_of_notMem_tsupport hy,zero_smul]
  have hs : HasCompactSupport g := c.hasCompactSupport.smul_right
  refine ⟨hs.toSchwartzMap hc,?_⟩
  filter_upwards [c.eventuallyEq_one_of_mem_ball (mem_ball_self c.rIn_pos)] with z hz
  change c z • w z = w z
  rw [hz,Pi.one_apply,one_smul]

theorem point_zero {u : Square} {F : Wave 2} (ho : IsOpen V) (hx : x ∈ V)
    (hf : ContinuousOn F V) (he : ⇑u =ᵐ[volume.restrict V] F)
    (h : ∀ f : Smooth, tsupport f ⊆ V → ⟪u,value f⟫ = 0) : F x = 0 := by
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp ho x hx
  let c : ContDiffBump x := ⟨r/4,r/2,by linarith,by linarith⟩
  have ht : tsupport ⇑c ⊆ V := by
    rw [ContDiffBump.tsupport_eq]
    exact (closedBall_subset_ball (show c.rOut < r from half_lt_self hr)).trans hb
  have hh := (down c).mul_val u
  rw [test_zero u h (down c) ht] at hh
  have hz : (fun z => c z • F z) =ᵐ[volume.restrict V] (fun _ => (0:ℂ)) := by
    filter_upwards [he,ae_restrict_of_ae hh,ae_restrict_of_ae (Lp.coeFn_zero ℂ 2 volume)]
      with z h1 h2 h3
    rw [← h1]
    exact h2.symm.trans h3
  have ht' := Measure.eqOn_open_of_ae_eq hz ho (c.continuous.continuousOn.smul hf)
    continuousOn_const hx
  simpa [c.one_of_mem_closedBall (mem_closedBall_self c.rIn_pos.le)] using ht'

theorem local_equation (ho : IsOpen V) (hx : x ∈ V)
    (m : Mask) (hk : IsCompact K) [CompactSpace K] (ha : m.Away K)
    (g : Smooth) (v : C(K,ℂ)) (hv : ∀ z : K, v z = g z.val)
    (u q : Square) (w Q : Wave 2) (hw : ContDiffOn ℝ (↑(⊤:ℕ∞)) w V) (hQ : ContinuousOn Q V)
    (hu : ⇑u =ᵐ[volume.restrict V] w) (hq : ⇑q =ᵐ[volume.restrict V] Q)
    (he : ∀ f : Smooth, ∀ hf : tsupport f ⊆ V,
      ⟪value (Ptest f),u⟫ + ⟪q,value f⟫ =
      weakSource (m.adj K) (tests V hk) v (ofSmooth f hf)) :
    -lap w x - w x + Q x = cutSource m.wave g x := by
  obtain ⟨p,hp⟩ := local_copy ho hx hw
  obtain ⟨W,hW,hop,hx'⟩ := _root_.mem_nhds_iff.mp (hp.and (ho.mem_nhds hx))
  have hsub : W ⊆ V := fun _ hz => (hW hz).2
  have hp' : u =ᵐ[volume.restrict W] value p := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hu,ae_restrict_of_ae (value_ae p),
      ae_restrict_mem hop.measurableSet] with z h1 h2 hz
    exact h1.trans ((hW hz).1.symm.trans h2.symm)
  let d := value (Ptest p) + q - value (m.source g)
  let F := fun z => Ptest p z + Q z - m.source g z
  have hF : ContinuousOn F W :=
    ((Ptest p).continuous.continuousOn.add (hQ.mono hsub)).sub (m.source g).continuous.continuousOn
  have hd : ⇑d =ᵐ[volume.restrict W] F := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hq,
      ae_restrict_of_ae (Lp.coeFn_sub (value (Ptest p) + q) (value (m.source g))),
      ae_restrict_of_ae (Lp.coeFn_add (value (Ptest p)) q),
      ae_restrict_of_ae (value_ae (Ptest p)),ae_restrict_of_ae (value_ae (m.source g))]
      with z h1 h2 h3 h4 h5
    simp only [d,F,h2,Pi.sub_apply,h3,Pi.add_apply,h1,h4,h5]
  have hz : F x = 0 := by
    apply point_zero hop hx' hF hd
    intro f hf
    have hh := he f (hf.trans hsub)
    rw [test_local hp' hop.measurableSet ((test_support f).trans hf),
      symmetry,source_pair m hk ha g v hv] at hh
    unfold d
    rw [inner_sub_left,inner_add_left,hh,sub_self]
  unfold F at hz
  rw [Ptest_apply,nearby_lap hp,hp.eq_of_nhds,m.source_eq] at hz
  exact sub_eq_zero.mp hz

end Rotating.Energy.Meridian
#print axioms Rotating.Energy.Meridian.local_equation
#print axioms Rotating.Energy.Meridian.source_pair
#print axioms Rotating.Energy.Meridian.local_copy
