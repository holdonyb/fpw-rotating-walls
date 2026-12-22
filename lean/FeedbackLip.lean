import Rotating.Return

noncomputable section
namespace Rotating
open Filter Topology Metric
open scoped NNReal

variable {X V Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

omit [NormedSpace ℝ X] [CompleteSpace X] in
theorem incident_bound {T : X → V →L[ℝ] V} {v u f : V} {x y : X} {t : ℝ}
    (hv : v = f + T x v) (hu : u = f + T y u)
    (hy : ‖T y‖ ≤ 1/2) (hl : ‖T y - T x‖ ≤ t * ‖y-x‖) :
    ‖u-v‖ ≤ (2*t*‖v‖)*‖y-x‖ := by
  have he : u-v = T y (u-v) + (T y - T x) v := by
    rw [map_sub,sub_apply]
    calc
      _ = (f + T y u) - (f + T x v) := congrArg₂ (· - ·) hu hv
      _ = _ := by abel
  have h := norm_add_le (T y (u-v)) ((T y - T x) v)
  rw [← he] at h
  have h1 := (T y).le_opNorm (u-v) |>.trans (mul_le_mul_of_nonneg_right hy (norm_nonneg _))
  have h2 := (T y - T x).le_opNorm v |>.trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _))
  linarith

omit [CompleteSpace X] [CompleteSpace Y] in
theorem feedback_bound {S : X × V → Y} {x : X} {v : V} {s : Set (X × V)}
    (hs : s ∈ 𝓝 (x,v)) {C : ℝ≥0} (hC : LipschitzOnWith C S s)
    (ha : AnalyticAt ℝ S (x,v)) {F : X → Y} (hF : DifferentiableAt ℝ F x)
    {T : X → V →L[ℝ] V} {f : V} {t : ℝ} (ht : 0 ≤ t)
    (hv : v = f + T x v) (he : F x = S (x,v))
    (sol : ∀ᶠ y in 𝓝 x, ‖T y‖ ≤ 1/2 ∧ ‖T y - T x‖ ≤ t * ‖y-x‖ ∧
      ∃ u, u = f + T y u ∧ F y = S (y,u)) :
    ‖fderiv ℝ F x - (fderiv ℝ S (x,v)).comp (ContinuousLinearMap.inl ℝ X V)‖ ≤
      C * (2*t*‖v‖) := by
  have hJ : HasFDerivAt (fun g => (g,v)) (ContinuousLinearMap.inl ℝ X V) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const v x)
  apply (hF.hasFDerivAt.sub (ha.hasStrictFDerivAt.hasFDerivAt.comp x hJ)).le_of_lip'
    (by positivity)
  obtain ⟨δ,hδ,hd⟩ := (nhds_basis_ball (x := (x,v))).mem_iff.mp hs
  have h0 : Tendsto (fun y => (2*t*‖v‖)*‖y-x‖) (𝓝 x) (𝓝 0) := by
    have h : Continuous (fun y => (2*t*‖v‖)*‖y-x‖) := by fun_prop
    simpa using h.tendsto x
  filter_upwards [sol,ball_mem_nhds x hδ,h0.eventually (gt_mem_nhds hδ)] with y h hy h'
  obtain ⟨hy1,hy2,u,hu,he'⟩ := h
  have hb := incident_bound hv hu hy1 hy2
  have hxy : (y,u) ∈ s := by
    apply hd
    rw [mem_ball,Prod.dist_eq,dist_eq_norm u]
    exact max_lt hy (hb.trans_lt h')
  have hxv : (y,v) ∈ s := hd (by rw [mem_ball,Prod.dist_eq,dist_self];exact max_lt hy hδ)
  have hle := hC.dist_le_mul _ hxy _ hxv
  rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg,dist_eq_norm,dist_eq_norm] at hle
  change ‖F y - S (y,v) - (F x - S (x,v))‖ ≤ _
  rw [he,he',sub_self,sub_zero,mul_assoc]
  exact hle.trans (mul_le_mul_of_nonneg_left hb C.coe_nonneg)


/-- Full feedback at the selected finite array. This needs no
differentiation of the return map, nor a common space of disk data.
Only the full physical trace F is differentiated. -/
theorem feedback_lipschitz {ι : Type*} {l : Filter ι}
    {S : X × V → Y} {v₀ : V} {A : X ≃L[ℝ] Y}
    (ha : AnalyticAt ℝ S (0,v₀))
    (href : HasFDerivAt (fun x => S (x,v₀)) A.toContinuousLinearMap 0)
    {x : ι → X} {v f : ι → V} {T : ι → X → V →L[ℝ] V}
    {t : ι → ℝ} {F : ι → X → Y}
    (hx : Tendsto x l (𝓝 0)) (hv : Tendsto v l (𝓝 v₀)) (ht : Tendsto t l (𝓝 0))
    (h : ∀ᶠ i in l, 0 ≤ t i ∧ v i = f i + T i (x i) (v i) ∧
      F i (x i) = S (x i,v i) ∧ DifferentiableAt ℝ (F i) (x i) ∧
      ∀ᶠ y in 𝓝 (x i), ‖T i y‖ ≤ 1/2 ∧ ‖T i y - T i (x i)‖ ≤ t i * ‖y-x i‖ ∧
        ∃ u, u = f i + T i y u ∧ F i y = S (y,u)) :
    ∀ᶠ i in l, ∃ B : X ≃L[ℝ] Y, HasFDerivAt (F i) B.toContinuousLinearMap (x i) := by
  let P := fun i => (x i,v i)
  let J := ContinuousLinearMap.inl ℝ X V
  have hp : Tendsto P l (𝓝 (0,v₀)) := hx.prodMk_nhds hv
  have hJ : HasFDerivAt (fun g => (g,v₀)) J 0 :=
    (hasFDerivAt_id (𝕜 := ℝ) (0:X)).prodMk (hasFDerivAt_const v₀ 0)
  have he := (ha.hasStrictFDerivAt.hasFDerivAt.comp 0 hJ).unique href
  let L := (ContinuousLinearMap.compL ℝ X (X × V) Y).flip J
  have hL : Tendsto (fun i => L (fderiv ℝ S (P i))) l (𝓝 A.toContinuousLinearMap) := by
    rw [← he]
    exact (L.continuous.tendsto _).comp (ha.fderiv.continuousAt.tendsto.comp hp)
  obtain ⟨C,s,hs,hC⟩ := ha.hasStrictFDerivAt.exists_lipschitzOnWith
  let D := fun i => fderiv ℝ (F i) (x i)
  have hd : Tendsto (fun i => D i - L (fderiv ℝ S (P i))) l (𝓝 0) := by
    have h0 := (((ht.const_mul 2).mul hv.norm).const_mul (C:ℝ))
    rw [mul_zero,zero_mul,mul_zero] at h0
    apply squeeze_zero_norm' _ h0
    filter_upwards [h,hp.eventually ha.eventually_analyticAt,hp.eventually (eventually_mem_nhds_iff.mpr hs)]
      with i hi hS hsi
    exact feedback_bound hsi hC hS hi.2.2.2.1 hi.1 hi.2.1 hi.2.2.1 hi.2.2.2.2
  have hD : Tendsto D l (𝓝 A.toContinuousLinearMap) := by
    simpa only [sub_add_cancel,zero_add] using hd.add hL
  filter_upwards [h,eventually_invertible A D hD] with i hi hb
  let e := LinearEquiv.ofBijective (D i).toLinearMap hb
  exact ⟨e.toContinuousLinearEquivOfContinuous (D i).continuous,hi.2.2.2.1.hasFDerivAt⟩

end Rotating
#print axioms Rotating.feedback_lipschitz