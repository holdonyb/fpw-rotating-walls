import Neutral
import AllDimensions

noncomputable section
namespace ScatteringTest
open Set Filter Topology Metric Laplacian
open scoped RealInnerProductSpace
variable {n : ℕ} {D : Set (Space n)} {k : ℝ} {s F : Space n → ℂ}

theorem wall_component (h : Rotating.regular D) : smoothWall D := by
  intro x hx
  obtain ⟨f,ha,hf,hd,r,hr,he⟩ := h x hx
  refine ⟨f,ha,hf,hd,?_⟩
  filter_upwards [ball_mem_nhds x hr] with y hy
  exact ⟨(he y hy).1.symm,(he y hy).2.symm⟩

theorem wall_union {m : ℕ} {V : Fin m → Set (Space n)}
    (h : ∀ i, Rotating.component (V i))
    (sep : ∀ i j, i ≠ j → Disjoint (closure (V i)) (closure (V j))) :
    smoothWall (⋃ i, V i) := by
  have op : IsOpen (⋃ i, V i) := isOpen_iUnion (fun i => (h i).1)
  intro x hx
  rw [op.frontier_eq,closure_iUnion_of_finite] at hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx.1
  have hn : x ∈ frontier (V i) := by
    rw [(h i).1.frontier_eq]
    exact ⟨hi,fun he => hx.2 (mem_iUnion.mpr ⟨i,he⟩)⟩
  have near : ∀ᶠ y in 𝓝 x, ∀ j, y ∈ closure (V j) → i = j := by
    refine eventually_all.mpr ?_
    intro j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ _ => hij
    have hj : x ∈ (closure (V j))ᶜ := disjoint_left.mp (sep i j hij) hi
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hj] with y hy
    exact fun h' => False.elim (hy h')
  obtain ⟨f,ha,hf,hd,he⟩ := wall_component (h i).2.2.2.1 x hn
  refine ⟨f,ha,hf,hd,?_⟩
  filter_upwards [near,he] with y hy he'
  have aux (W : Fin m → Set (Space n)) (hw : ∀ j, W j ⊆ closure (V j)) :
      y ∈ ⋃ j, W j ↔ y ∈ W i := by
    refine ⟨fun hm => ?_, fun hi' => mem_iUnion.mpr ⟨i,hi'⟩⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp hm
    rwa [hy j (hw j hj)]
  rw [he'.1,he'.2,op.frontier_eq,(h i).1.frontier_eq,closure_iUnion_of_finite,
    Set.mem_sdiff,Set.mem_sdiff,aux V (fun _ => subset_closure),
    aux (fun j => closure (V j)) (fun _ => Subset.rfl)]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem body (h : Rotating.admissible D) (hne : D.Nonempty) : obstacle D := by
  obtain ⟨hc,ho,m,V,rfl,hV,hs⟩ := h
  have hb : Bornology.IsBounded (⋃ i, V i) :=
    Bornology.isBounded_iUnion.mpr fun i => (hV i).2.2.1
  obtain ⟨x,hx⟩ := hne
  obtain ⟨i,_⟩ := mem_iUnion.mp hx
  refine ⟨⟨x,hx⟩,ho,hb.isCompact_closure,wall_union hV hs,
    isClosed_closure.isOpen_compl.isConnected_iff_isPathConnected.mp hc,
    m,lt_of_le_of_lt (Nat.zero_le i.val) i.isLt,V,rfl,?_,fun i j => hs i j⟩
  intro j
  obtain ⟨a,b,c,d,e⟩ := hV j
  exact ⟨a,b,c,wall_component d,e⟩

theorem at_infinity (hb : IsCompact (closure D)) :
    ∀ᶠ r : ℝ in atTop, ∀ e : Direction n, r • (e : Space n) ∈ (closure D)ᶜ := by
  obtain ⟨C,hC⟩ := isBounded_iff_forall_norm_le.mp hb.isBounded
  filter_upwards [eventually_gt_atTop C,eventually_ge_atTop (0:ℝ)] with r hr hp
  intro e he
  have hn : ‖(e : Space n)‖ = 1 := by simp
  have hle := hC _ he
  rw [norm_smul,Real.norm_of_nonneg hp,hn,mul_one] at hle
  exact hr.not_ge hle

theorem radiation (hb : IsCompact (closure D)) (hs : ContDiffOn ℝ 2 s (closure D)ᶜ)
    (ho : Rotating.outgoing k s) : radiates k s := by
  apply tendstoUniformly_iff.mpr
  intro ε hε
  obtain ⟨R,hR,h⟩ := ho ε hε
  filter_upwards [eventually_ge_atTop R, at_infinity hb] with r hr hall
  intro e
  have hd : DifferentiableAt ℝ s (r • e.val) :=
    (hs.contDiffAt (isClosed_closure.isOpen_compl.mem_nhds (hall e))).differentiableAt (by simp)
  have he : HasDerivAt (fun t : ℝ => t • e.val) e.val r := by
    simpa using! (hasDerivAt_id' r).smul_const e.val
  have ha := h r hr e.val (by simp)
  rw [show deriv (fun t : ℝ => s (t • e.val)) r = fderiv ℝ s (r • e.val) e.val from
    (hd.hasFDerivAt.comp_hasDerivAt r he).deriv] at ha
  rw [dist_zero_left,norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg (hR.le.trans hr) _)]
  exact ha


theorem far_field (hb : IsCompact (closure D)) (hs : ContinuousOn s Dᶜ)
    (hf : Rotating.far k s F) : profile k s (fun e => F e.val) := by
  obtain ⟨C,R,_,_,h⟩ := hf
  have lim : TendstoUniformly (fun (r : ℝ) (e : Direction n) =>
      (r ^ (((n : ℝ) - 1)/2)) • (Complex.exp (-Complex.I * k * r) * s (r • e.val)))
      (fun e => F e.val) atTop := by
    apply tendstoUniformly_iff.mpr
    intro ε hε
    have hz : Tendsto (fun r : ℝ => C/r) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    filter_upwards [hz.eventually (gt_mem_nhds hε),eventually_ge_atTop R] with r hr hr'
    intro e
    rw [dist_comm,dist_eq_norm_sub,Complex.real_smul,← mul_assoc]
    exact (h r hr' e.val (by simp)).trans_lt hr
  refine ⟨lim.continuous ?_,lim⟩
  apply Eventually.frequently
  filter_upwards [at_infinity hb] with r hr
  have hc : Continuous fun e : Direction n => s (r • e.val) :=
    hs.comp_continuous (continuous_const.smul continuous_subtype_val)
      (fun e he => hr e (subset_closure he))
  exact continuous_const.smul (continuous_const.mul hc)

theorem laplace {x : Space n} {u : Space n → ℂ} (hu : ContDiffAt ℝ 2 u x) :
    Rotating.lap u x = (Δ u) x := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  rw [Rotating.lap_frame hu b,InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u b]
  simp [iteratedFDeriv_two_apply]

theorem physical (d : Direction n) (hD : obstacle D)
    (h : Rotating.solves k d.val D s F) : soundSoft k d D s (fun e => F e.val) := by
  obtain ⟨hc,hz,hs,hp,ho,hf⟩ := h
  have he : Rotating.total k d.val s = incident k d + s := by
    ext x : 1
    simp [incident,Rotating.total,mul_assoc]
  have hi : ContDiff ℝ 2 (incident k d) := by
    apply ContDiff.cexp
    exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (contDiff_const.inner ℝ contDiff_id))
  have sub : s = Rotating.total k d.val s - incident k d := by rw [he,add_sub_cancel_left]
  have sc : ContinuousOn s Dᶜ := sub.symm ▸ (hc.sub hi.continuous.continuousOn)
  have sd : ContDiffOn ℝ 2 s (closure D)ᶜ := sub.symm ▸ (hs.sub hi.contDiffOn)
  refine ⟨sc,sd,?_,?_,radiation hD.2.2.1 sd ho,far_field hD.2.2.1 sc hf⟩
  · intro x hx
    rw [← he,← laplace (hs.contDiffAt (isClosed_closure.isOpen_compl.mem_nhds hx))]
    exact hp x hx
  · rw [← he]
    exact hz

theorem matched : counterexamples := by
  intro n hn k hk d
  obtain ⟨D,E,s,F,hD,hE,hnD,hnE,hsub,hcl,h1,h2⟩ :=
    Rotating.all_dimensions n hn k hk d.val (by simp)
  have a := body hD hnD
  have b := body hE hnE
  exact ⟨D,E,s,fun e => F e.val,a,b,hsub,hcl,physical d a h1,physical d b h2⟩

theorem rejected (hn : 3 ≤ n) (k : ℝ) (hk : 0 < k) (d : Direction n) : ¬ uniqueness k d :=
  fails_at_each matched hn k hk d

end ScatteringTest
#print axioms ScatteringTest.matched
#print axioms ScatteringTest.rejected
