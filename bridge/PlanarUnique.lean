import FPW.RegularSeries
import FPW.FarField
import RellichCircle

noncomputable section
namespace FPW.PlanarUnique
open Filter Topology Metric Set RegularFourier
open scoped Real RealInnerProductSpace
set_option maxHeartbeats 1600000
variable {D : Set ℂ} {u : Field} {R : ℝ}

theorem disk (h : Helmholtz 1 u (ball 0 R)) (hR : 0 < R) (hz : ∀ᶠ z in 𝓝 (0:ℂ), u z = 0) :
    ∀ z ∈ ball (0:ℂ) R, u z = 0 := by
  obtain ⟨ε,hε,he⟩ := Metric.nhds_basis_ball.eventually_iff.mp hz
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min hR hε)
  have hc (n : ℤ) : scalar u R n = 0 := by
    have hconst : scalar u R n = amplitude u n r := by
      apply isOpen_Ioo.is_const_of_deriv_eq_zero (s := Ioo 0 R) (f := amplitude u n)
        isPreconnected_Ioo
        (fun _ hy => (amplitude_hasDerivAt h n hy).differentiableAt.differentiableWithinAt)
        (fun _ hy => (amplitude_hasDerivAt h n hy).deriv)
        (show R/2 ∈ Ioo 0 R by constructor <;> linarith)
        ⟨hr,hr'.trans_le (min_le_left _ _)⟩
    have hn : coeff u n =ᶠ[𝓝 r] fun _ => 0 := by
      filter_upwards [Ioo_mem_nhds hr (hr'.trans_le (min_le_right _ _))] with t ht
      have ht' : |t| < ε := by rw [abs_of_pos ht.1];exact ht.2
      have ht0 (θ : ℝ) : trace u t θ = 0 := he (point_mem ht' θ)
      simp [coeff,mean,ht0]
    have h' := coeff_hasDerivAt h n (r := r)
      (by rw [abs_of_pos hr];exact hr'.trans_le (min_le_left _ _))
    have hd : coeffD u n r = 0 := h'.unique
      ((hasDerivAt_const r (0:ℂ)).congr_of_eventuallyEq hn)
    rw [hconst,amplitude,partner,hd,hn.self_of_nhds]
    simp
  intro z hz'
  have ht : ‖z‖ ∈ Ico 0 R := ⟨norm_nonneg _,by simpa using hz'⟩
  have H := (hasSum_besselJ h ht (Complex.arg z)).tsum_eq
  simpa [hc,oscExp,Complex.norm_mul_exp_arg_mul_I] using H.symm

theorem shift_second (c v z : ℂ) (f : Field) :
    second (fun x => f (c+x)) v z = second f v (c+z) := by
  unfold second
  simp only [fderiv_comp_add_left]
  rw [fderiv_comp_add_left (𝕜 := ℝ) (f := fun y => fderiv ℝ f y v) (x := z) c]

theorem propagate (h : Helmholtz 1 u D) {c : ℂ}
    (hR : 0 < R) (hc : ball c R ⊆ D) (hz : ∀ᶠ z in 𝓝 c, u z = 0) :
    ∀ z ∈ ball c R, u z = 0 := by
  have hmap : MapsTo (fun z => c+z) (ball (0:ℂ) R) D := by
    intro z h'
    apply hc
    simpa [mem_ball,dist_eq_norm] using h'
  have hshift : Helmholtz 1 (fun z => u (c+z)) (ball 0 R) := by
    refine ⟨h.1.comp (f := fun z => c+z) (by fun_prop) hmap,?_⟩
    intro z hz'
    rw [shift_second,shift_second]
    exact h.2 _ (hmap hz')
  have he : Tendsto (fun z => c+z) (𝓝 (0:ℂ)) (𝓝 c) := by
    simpa only [add_zero] using (show Continuous (fun z : ℂ => c+z) by fun_prop).tendsto 0
  intro z h'
  have hm : z-c ∈ ball 0 R := by simpa [mem_ball,dist_eq_norm] using h'
  simpa using disk hshift hR (he.eventually hz) (z-c) hm

theorem continuation (ho : IsOpen D) (hc : IsPreconnected D) (h : Helmholtz 1 u D)
    (hz : ∃ z ∈ D, ∀ᶠ y in 𝓝 z, u y = 0) : ∀ z ∈ D, u z = 0 := by
  let Z := interior {z | u z = 0}
  obtain ⟨z,hz,hz'⟩ := hz
  have hsub : closure Z ∩ D ⊆ Z := by
    rintro x ⟨hx,hD⟩
    obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp ho x hD
    obtain ⟨y,hy,hy'⟩ := Metric.mem_closure_iff.mp hx (r/2) (half_pos hr)
    have hy0 : ∀ᶠ z in 𝓝 y, u z = 0 := mem_interior_iff_mem_nhds.mp hy
    have hb' : ball y (r/2) ⊆ D := by
      intro w hw
      exact hb (mem_ball.mpr (by linarith [mem_ball.mp hw,dist_triangle w y x,dist_comm x y]))
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [isOpen_ball.mem_nhds (mem_ball.mpr hy')] with w hw
    exact propagate h (half_pos hr) hb' hy0 w hw
  have hs := hc.subset_of_closure_inter_subset (u := Z) isOpen_interior
    ⟨z,hz,mem_interior_iff_mem_nhds.mpr hz'⟩ hsub
  exact fun _ hx => interior_subset (s := {z | u z = 0}) (hs hx)

/-- The C² equation on an arbitrary open set is enough. The disk excluded
by the polar coordinates may contain every obstacle. -/
theorem polar (ho : IsOpen D) (h : Helmholtz 1 u D)
    (hR : 0 ≤ R) (hout : ∀ z : ℂ, R < ‖z‖ → z ∈ D) (hs : Sommerfeld 1 u) :
    Rotating.RellichMode.Exterior R (trace u) (radial u) (radial₂ u) (angular u) (angular₂ u) := by
  have hpt (r : ℝ) (hr : R < r) (t : ℝ) : point r t ∈ D :=
    hout _ (by rw [norm_point,abs_of_pos (hR.trans_lt hr)]; exact hr)
  have hd : ContDiffOn ℝ 1 (fderiv ℝ u) D := h.1.fderiv_of_isOpen ho (by norm_num)
  have hdd : ContinuousOn (fderiv ℝ (fderiv ℝ u)) D :=
    (hd.fderiv_of_isOpen ho (m := 0) (by norm_num)).continuousOn
  have d₁ {z : ℂ} (hz : z ∈ D) : HasFDerivAt u (fderiv ℝ u z) z :=
    ((h.1.contDiffAt (ho.mem_nhds hz)).differentiableAt (by norm_num)).hasFDerivAt
  have d₂ {z : ℂ} (hz : z ∈ D) :
      HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) z) z :=
    ((hd.contDiffAt (ho.mem_nhds hz)).differentiableAt one_ne_zero).hasFDerivAt
  have he {z : ℂ} (hz : z ∈ D) (e : ℂ) :
      second u e z = fderiv ℝ (fderiv ℝ u) z e e := by
    unfold second
    rw [((d₂ hz).clm_apply (hasFDerivAt_const e z)).fderiv]
    simp
  let P := Function.uncurry point
  let S := Rotating.RellichMode.outer R
  have hP : ContinuousOn P S := by
    change ContinuousOn (fun z : ℝ × ℝ => (z.1:ℂ) * oscExp z.2) S
    unfold oscExp
    fun_prop
  have hm : MapsTo P S D := fun z hz => hpt _ hz.1 _
  have hc : ContinuousOn (fun z : ℝ × ℝ => oscExp z.2) S := by unfold oscExp; fun_prop
  have hc₀ : ContinuousOn (Function.uncurry (trace u)) S := h.1.continuousOn.comp hP hm
  have hc₁ : ContinuousOn (Function.uncurry (radial u)) S := (hd.continuousOn.comp hP hm).clm_apply hc
  have hc₂ : ContinuousOn (Function.uncurry (radial₂ u)) S :=
    ((hdd.comp hP hm).clm_apply hc).clm_apply hc
  refine ⟨hR,hc₀,hc₁,hc₂,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro r hr
    have ht : Continuous tangent := by unfold tangent oscExp; fun_prop
    exact continuous_const.mul ((hd.continuousOn.comp_continuous (continuous_point r)
      (fun t => hpt r hr t)).clm_apply ht)
  · intro r hr
    exact (continuous_const.mul ((Rotating.Circle.continuous_slice hc₀ hr).add
      (Rotating.Circle.continuous_slice hc₂ hr))).add
        (continuous_const.mul (Rotating.Circle.continuous_slice hc₁ hr))
  · intro r _ t
    unfold trace point
    rw [oscExp_add_period]
  · intro r hr t
    exact (d₁ (hpt r hr t)).comp_hasDerivAt r (hasDerivAt_point_radial r t)
  · intro r hr t
    have hv := (d₂ (hpt r hr t)).comp_hasDerivAt r (hasDerivAt_point_radial r t)
    refine (hv.clm_apply (hasDerivAt_const r (oscExp t))).congr_deriv ?_
    rw [map_zero,add_zero]
    rfl
  · intro r hr t
    refine ((d₁ (hpt r hr t)).comp_hasDerivAt t (point_angular_deriv r t)).congr_deriv ?_
    rw [map_smul,Complex.real_smul]
    rfl
  · intro r hr t
    have hz := hpt r hr t
    have hv := (d₂ hz).comp_hasDerivAt t (point_angular_deriv r t)
    refine ((hv.clm_apply (tangent_deriv t)).const_mul (r:ℂ)).congr_deriv ?_
    have hH := h.2 _ hz
    rw [Complex.ofReal_one,one_pow,one_mul,he hz,he hz,← hessian_trace_rotation _ t] at hH
    unfold angular₂ trace radial₂ radial
    simp only [Function.comp_apply,map_smul,smul_apply,map_neg]
    simp only [Complex.real_smul]
    linear_combination (r:ℂ)^2 * hH
  · intro r hr t
    have hp : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hR.trans_lt hr).ne'
    unfold angular₂
    field_simp
    ring
  · intro ε hε
    obtain ⟨b,_,hb⟩ := hs ε hε
    filter_upwards [eventually_ge_atTop b] with r hr
    intro t
    simpa only [Complex.ofReal_one,mul_one,trace,radial,point] using hb r hr (oscExp t) (norm_oscExp t)

/-- Direct exterior uniqueness for the planar Helmholtz equation from one
zero flux integral. The field need only be C² inside the open exterior. -/
theorem outgoing_unique (ho : IsOpen D) (hc : IsPreconnected D) (h : Helmholtz 1 u D)
    (hR : 0 ≤ R) (hout : ∀ z : ℂ, R < ‖z‖ → z ∈ D) (hs : Sommerfeld 1 u)
    {r : ℝ} (hr : R < r)
    (hz : (∫ t in (0:ℝ)..2*π, ⟪radial u r t,Complex.I * trace u r t⟫) = 0) :
    ∀ z ∈ D, u z = 0 := by
  have hv := Rotating.RellichMode.exterior_zero (polar ho h hR hout hs) hr hz
  have hnorm : R < ‖(r:ℂ)‖ := by rw [Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (hR.trans_lt hr)];exact hr
  apply continuation ho hc h
  refine ⟨r,hout _ hnorm,?_⟩
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hnorm)] with z hz'
  simpa only [trace,point,oscExp,Complex.norm_mul_exp_arg_mul_I] using hv ‖z‖ hz' z.arg

end FPW.PlanarUnique
#print axioms FPW.PlanarUnique.outgoing_unique
#print axioms FPW.PlanarUnique.continuation
