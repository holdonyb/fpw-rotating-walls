import LineLimits
noncomputable section
namespace Rotating.Line
open FPW Filter Topology Real Set MeasureTheory
variable {D U t : ℝ} {A : ℂ}

def B (A : ℂ) (d : ℝ) := if hd : 0 ≤ d then (J_exists A hd).choose else 0
theorem Blim (A : ℂ) (hd : 0 ≤ D) : Tendsto (fun U => J A U D) atTop (𝓝 (B A D)) := by
  rw [B,dif_pos hd]
  exact (J_exists A hd).choose_spec

theorem Bder (A : ℂ) (hd : 0 < D) :
    HasDerivAt (B A) (-(D:ℂ) * F A D) D :=
  hasDerivAt_of_tendstoUniformlyOn isOpen_Ioi ((uniform_grad A).mono Ioi_subset_Ici_self)
    (Eventually.of_forall fun U x _ => Jder A U x)
    (fun _ hx => Blim A (le_of_lt hx)) hd

def err (A : ℂ) (U M : ℝ) := ‖J A U 0 - -A‖ + (3 * ‖A‖ / U) * M
theorem err_lim (A : ℂ) (M : ℝ) : Tendsto (fun U => err A U M) atTop (𝓝 0) := by
  have h := ((Jzero_lim A).sub_const (-A)).norm.add
    ((tendsto_const_nhds.div_atTop tendsto_id :
      Tendsto (fun U : ℝ => 3*‖A‖/U) atTop (𝓝 0)).mul_const M)
  simpa [err] using h

theorem Bbound (A : ℂ) {M : ℝ} (hu : 0 < U) (hd : 0 ≤ D) (hm : D ≤ M) :
    ‖J A U D - B A D‖ ≤ err A U M := by
  apply le_trans _ (show err A U D ≤ err A U M from
    add_le_add le_rfl (mul_le_mul_of_nonneg_left hm (by positivity)))
  have h1 := (tendsto_const_nhds (x := J A U D) |>.sub (Blim A hd)).norm
  have h2 := ((tendsto_const_nhds (x := J A U 0) |>.sub (Jzero_lim A)).norm).add
    (((tendsto_const_nhds (x := 3*‖A‖/U)).add (tendsto_const_nhds.div_atTop tendsto_id :
      Tendsto (fun V : ℝ => 3*‖A‖/V) atTop (𝓝 0))).mul_const D)
  rw [add_zero] at h2
  apply le_of_tendsto_of_tendsto h1 h2
  filter_upwards [eventually_gt_atTop (0:ℝ)] with V hv using Jdiff A hu hv hd

theorem Bzero (A : ℂ) : Tendsto (B A) (𝓝[>] 0) (𝓝 (-A)) := by
  have he : B A 0 = -A := tendsto_nhds_unique (Blim A le_rfl) (Jzero_lim A)
  have hu : TendstoUniformlyOn (J A) (B A) atTop (Icc 0 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε h
    filter_upwards [eventually_gt_atTop (0:ℝ),(err_lim A 1).eventually (gt_mem_nhds h)]
      with U hu ht d hd
    rw [dist_comm,dist_eq_norm]
    exact (Bbound A hu hd.1 hd.2).trans_lt ht
  have h0 : ∀ᶠ U in (atTop : Filter ℝ), ContinuousOn (J A U) (Icc 0 1) :=
    Eventually.of_forall fun U x _ => (Jder A U x).continuousAt.continuousWithinAt
  have h := hu.continuousOn h0.frequently 0 ⟨le_rfl,zero_le_one⟩
  rw [← he]
  apply h.mono_of_mem_nhdsWithin
  exact nhdsWithin_mono _ Ioi_subset_Ici_self (Icc_mem_nhdsGE zero_lt_one)

def correction (A : ℂ) (U d : ℝ) := y A d U / (Complex.I * R U * d)
def fixed (A : ℂ) (U d : ℝ) := W A U d - correction A U d

theorem fixed_der (A : ℂ) (U : ℝ) (hd : 0 < D) :
    HasDerivAt (fixed A U) ((J A U D + correction A U D) / D) D := by
  have h := (((eD A D U).mul_const (U:ℂ)).div_const (R U:ℂ)).div
    ((hasDerivAt_id' D).ofReal_comp.const_mul (Complex.I * R U))
    (mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Rnz U)) (Complex.ofReal_ne_zero.mpr hd.ne'))
  convert! (Wder A U hd).sub h using 1
  simp only [correction,y,Complex.ofReal_one]
  have := Rnz U
  have := Complex.ofReal_ne_zero.mpr hd.ne'
  field_simp
  ring

theorem corr_bound (A : ℂ) (hu : 0 < U) {a : ℝ} (ha : 0 < a) (hd : a ≤ D) :
    ‖correction A U D‖ ≤ ‖A‖ / (U*a) := by
  have hp := ha.trans_le hd
  have hr := Rpos U
  have hh := Rge U
  rw [correction,y,norm_div,norm_div,norm_mul,enorm,norm_mul,norm_mul,Complex.norm_I,one_mul]
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu,abs_of_pos hr,abs_of_pos hp]
  apply le_trans _ (div_le_div_of_nonneg_left (norm_nonneg A) (show 0 < U*a by positivity) (show U*a ≤ R U*D by gcongr))
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ hr]
  gcongr

theorem Fder (A : ℂ) (hd : 0 < D) :
    HasDerivAt (F A) (B A D / D) D := by
  let a := D/2
  let M := D+1
  have ha : 0 < a := half_pos hd
  have hlim : Tendsto (fun U : ℝ => ‖A‖ / (U*a)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.atTop_mul_const ha)
  have hu : TendstoUniformlyOn
      (fun U d : ℝ => (J A U d + correction A U d) / (d:ℂ))
      (fun d : ℝ => B A d / (d:ℂ)) atTop (Ioo a M) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have ht := ((err_lim A M).add hlim).div_const a
    rw [add_zero,zero_div] at ht
    filter_upwards [eventually_gt_atTop (0:ℝ),ht.eventually (gt_mem_nhds hε)] with U hU h d hD
    have hd' := ha.trans hD.1
    rw [dist_comm,dist_eq_norm,← sub_div,norm_div,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hd',add_sub_right_comm]
    apply lt_of_le_of_lt _ h
    apply (div_le_div_of_nonneg_left (norm_nonneg _) ha hD.1.le).trans
    exact div_le_div_of_nonneg_right ((norm_add_le _ _).trans (add_le_add
      (Bbound A hU hd'.le hD.2.le) (corr_bound A hU ha hD.1.le))) ha.le
  refine hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo hu
    (Eventually.of_forall fun U d h => fixed_der A U (ha.trans h.1)) ?_
    ⟨half_lt_self hd,lt_add_one _⟩
  intro d h
  have hl : Tendsto (fun U => correction A U d) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hlim
    filter_upwards [eventually_gt_atTop (0:ℝ)] with U hU using corr_bound A hU ha h.1.le
  simpa only [fixed,sub_zero] using (Wlim A (ha.trans h.1)).sub hl

end Rotating.Line
#print axioms Rotating.Line.Fder