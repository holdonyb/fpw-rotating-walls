import Exterior.Free

noncomputable section
namespace Rotating
open Filter Topology
variable {n : ℕ} {G D : ℝ → ℂ} {A : ℂ} {x y : Point n}

def onRadius (G : ℝ → ℂ) (y : Point n) : Wave n := fun x => G ‖x-y‖

theorem radial_gradient (hp : x ≠ y) {z : ℂ} (hd : HasDerivAt G z ‖x-y‖)
    (i : Fin n) :
    fderiv ℝ (onRadius G y) x (EuclideanSpace.single i 1) =
      (↑((x-y) i) : ℂ) * (z / ‖x-y‖) := by
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hp)
  have h := ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y).norm_sq.sqrt (pow_ne_zero 2 hn)
  simp only [Real.sqrt_sq (norm_nonneg _),id_eq] at h
  have hg := hd.hasFDerivAt.comp x h
  change fderiv ℝ (G ∘ fun a => ‖a-y‖) x _ = _
  rw [hg.fderiv]
  simp [ContinuousLinearMap.comp_apply,innerSL_apply_apply,EuclideanSpace.inner_single_right,
    Complex.real_smul]
  have := Complex.ofReal_ne_zero.mpr hn
  field_simp

theorem radial_second (h : Profile n G D A) (hp : x ≠ y)
    (i : Fin n) :
    fderiv ℝ (fun v => fderiv ℝ (onRadius G y) v (EuclideanSpace.single i 1)) x
      (EuclideanSpace.single i 1) =
    nextG 1 D ‖x-y‖ + (↑((x-y) i ^ 2 : ℝ) : ℂ) * (nextD 1 n G D ‖x-y‖ / ‖x-y‖) := by
  let b : Point n := EuclideanSpace.single i 1
  let l := fun v : Point n => (↑((v-y) i) : ℂ)
  let u := onRadius (nextG 1 D) y
  have he : (fun v => fderiv ℝ (onRadius G y) v b) =ᶠ[𝓝 x] fun v => l v * u v := by
    filter_upwards [eventually_ne_nhds hp] with v hv
    have h1 := h.first _ (norm_sub_pos_iff.mpr hv)
    simpa [l,u,b,onRadius,nextG] using radial_gradient hv h1 i
  have h2 := (h.raise_deriv 1 (norm_sub_pos_iff.mpr hp)).1
  have h3 : DifferentiableAt ℝ u x := h2.differentiableAt.comp x
    ((differentiableAt_id.sub_const y).norm ℝ (sub_ne_zero.mpr hp))
  let L : Point n →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj i)
  have hl : HasFDerivAt l L x := by
    change HasFDerivAt (fun v => L (v-y)) L x
    simpa only [map_sub] using (L.hasFDerivAt (x := x)).sub_const (L y)
  change fderiv ℝ (fun v => fderiv ℝ (onRadius G y) v b) x b = _
  rw [he.fderiv_eq,(hl.fun_mul h3.hasFDerivAt).fderiv]
  have hb : L b = 1 := by simp [L,b]
  have hu : fderiv ℝ u x b = _ := radial_gradient hp h2 i
  simp only [add_apply,smul_apply,smul_eq_mul,hb,hu]
  simp [l,u,onRadius]
  ring

theorem lap_off_pole (h : Profile n G D A) (hp : x ≠ y) :
    lap (onRadius G y) x + onRadius G y x = 0 := by
  unfold lap
  simp_rw [radial_second h hp]
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← Finset.sum_mul,← Complex.ofReal_sum,← EuclideanSpace.real_norm_sq_eq]
  unfold nextD nextG onRadius
  have hn := Complex.ofReal_ne_zero.mpr (norm_sub_pos_iff.mpr hp).ne'
  rw [Complex.ofReal_pow]
  field_simp
  ring


theorem Profile.smooth (h : Profile n G D A) (j : ℕ) :
    ContDiffOn ℝ j G (Set.Ioi 0) ∧ ContDiffOn ℝ j D (Set.Ioi 0) := by
  have h1 : DifferentiableOn ℝ G (Set.Ioi 0) :=
    fun r hr => (h.first r hr).differentiableAt.differentiableWithinAt
  have h2 : DifferentiableOn ℝ D (Set.Ioi 0) :=
    fun r hr => (h.second r hr).differentiableAt.differentiableWithinAt
  induction j with
  | zero => simpa only [Nat.cast_zero,contDiffOn_zero] using
      And.intro h1.continuousOn h2.continuousOn
  | succ j ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨⟨h1,by simp,ih.2.congr (fun r hr => (h.first r hr).deriv)⟩,h2,by simp,?_⟩
    have hi : ContDiffOn ℝ j (fun r : ℝ => r⁻¹) (Set.Ioi 0) :=
      contDiffOn_id.inv (fun _ hr => ne_of_gt hr)
    have he : ContDiffOn ℝ j (odeR n G D) (Set.Ioi 0) := by
      apply (ih.1.neg.sub (hi.smul (contDiffOn_const (c := ((n:ℂ)-1)) |>.mul ih.2))).congr
      intro r _
      simp [odeR,Complex.real_smul,div_eq_mul_inv,mul_comm]
    exact he.congr fun r hr => (h.second r hr).deriv

theorem Profile.smooth_off_pole (h : Profile n G D A) (hp : x ≠ y) (j : ℕ) :
    ContDiffAt ℝ j (onRadius G y) x := by
  have hn := norm_sub_pos_iff.mpr hp
  have hi : ContDiffAt ℝ j G ‖x-y‖ := (h.smooth j).1.contDiffAt (lt_mem_nhds hn)
  exact hi.comp x ((contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.mpr hp))

end Rotating
#print axioms Rotating.Profile.smooth_off_pole
#print axioms Rotating.lap_off_pole
