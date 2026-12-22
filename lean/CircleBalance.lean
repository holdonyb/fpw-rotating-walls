import RadialMask
import AnnularParseval

noncomputable section
namespace Rotating.Energy.ProfileCut
open MeasureTheory Set Metric Filter Topology RellichMode Circle
open scoped RealInnerProductSpace Real
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096

abbrev coords := Complex.orthonormalBasisOneI.repr
def unit (t : ℝ) : Plane := coords (oscExp t)
theorem unit_norm (t : ℝ) : ‖unit t‖ = 1 := by simp [unit]

theorem polar_coords (r t : ℝ) :
    coords (Complex.polarCoord.symm (r,t)) = r • unit t := by
  rw [unit,← map_smul,Complex.polarCoord_symm_apply,Complex.real_smul,oscExp,
    Complex.exp_mul_I]
  simp

variable {a b c : ℝ} {U V W D B : Function2}

theorem rectangle (ha : 0 < a) (hab : a < b) (f : Wave 2) :
    (∫ x, (mask ha hab).flow f x) =
    ∫ q in (Icc a b ×ˢ Ioo (-π) π : Set (ℝ × ℝ)),
      q.1 * (mask ha hab).flow f (q.1 • unit q.2) := by
  have hm : MeasurableEmbedding coords := coords.toHomeomorph.measurableEmbedding
  rw [← coords.measurePreserving.integral_comp hm,
    ← Complex.integral_comp_polarCoord_symm,polarCoord_target]
  have hp (q : ℝ × ℝ) : coords (Complex.polarCoord.symm q) = q.1 • unit q.2 :=
    polar_coords q.1 q.2
  simp_rw [hp,smul_eq_mul]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (measurableSet_Ioi.prod measurableSet_Ioo)
    (Set.prod_mono (fun _ hx => ha.trans_le hx.1) Subset.rfl)
  rintro ⟨r,t⟩ ⟨⟨hr,ht⟩,h⟩
  have hh : r • unit t ∉ Shell.annulus a b := by
    intro hy
    apply h
    refine ⟨?_,ht⟩
    simpa only [Shell.annulus,mem_setOf_eq,norm_smul,unit_norm,Real.norm_eq_abs,
      abs_of_pos (show 0 < r from hr),mul_one] using hy
  obtain ⟨k,hk⟩ := away ha hab _ hh
  have he (i : Fin 2) : partialR i (mask ha hab).a (r • unit t) = 0 := by
    rw [partialR,hk.fderiv_eq,fderiv_const_apply]; rfl
  simp [Mask.flow,he]

theorem collapse (h : Exterior c U V W D B) (ha : c < a) (hab : a < b) :
    (∫ q in (Icc a b ×ˢ Ioo (-π) π : Set (ℝ × ℝ)),
      q.1 * (deriv (profile a b) q.1 * ⟪V q.1 q.2,Complex.I * U q.1 q.2⟫)) =
        -net U V a := by
  let S := Icc a b ×ˢ Icc (-π) π
  have hs : S ⊆ outer c := fun _ hq => ⟨ha.trans_le hq.1.1,mem_univ _⟩
  have hc : ContDiff ℝ 1 (profile a b) := (contDiff_infty.mp (smooth a b)) 1
  have hd := hc.continuous_deriv (by simp)
  let G := fun q : ℝ × ℝ => q.1 * (deriv (profile a b) q.1 * ⟪V q.1 q.2,Complex.I * U q.1 q.2⟫)
  have hG : ContinuousOn G S :=
    continuous_fst.continuousOn.mul ((hd.comp continuous_fst).continuousOn.mul
      ((h.first.mono hs).inner (continuousOn_const.mul (h.value.mono hs))))
  have hi : IntegrableOn G (Icc a b ×ˢ Ioo (-π) π) :=
    (hG.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Subset.rfl Ioo_subset_Icc_self)
  refine (setIntegral_prod G hi).trans ?_
  have he : (∫ r in Icc a b, ∫ t in Ioo (-π) π, G (r,t)) =
      ∫ r in Icc a b, deriv (profile a b) r * net U V a := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro r hr
    have hx := ha.trans_le hr.1
    simp only [G,integral_const_mul]
    rw [mul_left_comm, h.polar_flux hx,h.constant_flux hx ha]
  rw [he,integral_mul_const,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab.le,
    intervalIntegral.integral_deriv_eq_sub (fun x _ => hc.differentiable (by simp) x)
      (hd.intervalIntegrable _ _),left hab le_rfl,right hab le_rfl,zero_sub,neg_one_mul]

theorem circle_zero (h : Exterior c U V W D B) (ha : c < a) (hab : a < b)
    (f : Wave 2) (hu : ∀ r > c, ∀ t, U r t = f (r • unit t))
    (hv : ∀ r > c, ∀ t, V r t = fderiv ℝ f (r • unit t) (unit t))
    (hz : (∫ x, (mask (h.radius.trans_lt ha) hab).flow f x) = 0) :
    ∀ r > c, ∀ t, U r t = 0 := by
  have hp := h.radius.trans_lt ha
  rw [rectangle hp hab] at hz
  have he : -net U V a = 0 := by
    rw [← collapse h ha hab]
    refine Eq.trans (setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Ioo) ?_) hz
    rintro ⟨r,t⟩ ⟨hr,_⟩
    have hx := ha.trans_le hr.1
    dsimp only
    rw [along hp hab f (unit t) (unit_norm t) (h.radius.trans_lt hx),hu r hx,hv r hx]
  apply exterior_zero h ha
  exact (mul_eq_zero.mp (neg_eq_zero.mp he)).resolve_left hp.ne'

end Rotating.Energy.ProfileCut
#print axioms Rotating.Energy.ProfileCut.circle_zero
