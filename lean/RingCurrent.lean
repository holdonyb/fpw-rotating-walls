import EnergyCurrent
import RingField
noncomputable section
namespace Rotating.Energy
open MeasureTheory Set Metric Filter Topology Weak Shell Dilation
open scoped RealInnerProductSpace
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096

namespace Mask
variable (m : Mask) {Ω K : Set Plane}

def flow (f : Wave 2) (x : Plane) : ℝ :=
  ∑ i : Fin 2, partialR i m.a x * ⟪partialD i f x,Complex.I * f x⟫

theorem skew_point (a b : ℂ) :
    ⟪a,Complex.I * b⟫ = -⟪b,Complex.I * a⟫ := by
  change ⟪a,Complex.I • b⟫ = -⟪b,Complex.I • a⟫
  rw [real_inner_comm (Complex.I • b),real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ,
    inner_smul_left,inner_smul_right,Complex.conj_I,neg_mul,map_neg]

theorem flow_integral (g : Smooth) :
    m.bracket univ univ (ofSmooth g (subset_univ _)) (im (ofSmooth g (subset_univ _))) =
      -2 * ∫ x, m.flow g x := by
  let v := value g
  let d := fun i => value (diff i g)
  let f := fun i x => ⟪multiply (m.D i) v x,(Complex.I • d i : Square) x⟫ -
    ⟪multiply (m.D i) (d i) x,(Complex.I • v : Square) x⟫
  have hi (i : Fin 2) : Integrable (f i) :=
    (L2.integrable_inner (𝕜 := ℝ) _ _).sub (L2.integrable_inner _ _)
  have he (i : Fin 2) : ∀ᵐ x, f i x =
      -2 * (partialR i m.a x * ⟪partialD i g x,Complex.I * g x⟫) := by
    filter_upwards [m.mul_slope i v,m.mul_slope i (d i),Lp.coeFn_smul Complex.I (d i),
      Lp.coeFn_smul Complex.I v,value_ae g,value_ae (diff i g)] with x h1 h2 h3 h4 h5 h6
    change v x = _ at h5
    change d i x = _ at h6
    rw [diff_apply] at h6
    unfold f
    rw [h1,h2,h3,h4,Pi.smul_apply,Pi.smul_apply,h5,h6,real_inner_smul_left,
      real_inner_smul_left,smul_eq_mul,smul_eq_mul,skew_point (g x)]
    ring
  rw [bracket_apply,← integral_const_mul]
  change (∑ i, (⟪multiply (m.D i) v,Complex.I • d i⟫ -
    ⟪multiply (m.D i) (d i),Complex.I • v⟫)) = _
  simp_rw [L2.inner_def,← integral_sub (L2.integrable_inner (𝕜 := ℝ) _ _)
    (L2.integrable_inner _ _)]
  change (∑ i, ∫ x, f i x) = _
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr he] with x hx
  rw [flow,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => hx i)

theorem local_flow (hk : IsClosed K) (ha : m.Away K) (u : H Ω)
    (he : ∀ v, helm Ω u (m.cut (V := Ω) inter_subset_left v) = 0)
    (f : Wave 2) (hf : ⇑(restrictValue Ω u) =ᵐ[volume.restrict K] f)
    (g : Smooth) (hg : ∀ x ∈ K, ⇑g =ᶠ[𝓝 x] f) :
    (∫ x, m.flow f x) = 0 := by
  have heq : ⇑(restrictValue Ω u) =ᵐ[volume.restrict K]
      ⇑(restrictValue univ (ofSmooth g (subset_univ _))) := by
    filter_upwards [ae_restrict_mem hk.measurableSet,hf,ae_restrict_of_ae (value_ae g)]
      with x hx h1 h2
    exact h1.trans ((hg x hx).eq_of_nhds.symm.trans h2.symm)
  have hp := m.current_zero u he
  rw [m.local_current hk ha u _ heq,flow_integral] at hp
  have hz := (mul_eq_zero.mp hp).resolve_left (by norm_num)
  refine Eq.trans (integral_congr_ae ?_) hz
  filter_upwards with x
  apply Finset.sum_congr rfl
  intro i _
  by_cases hx : x ∈ K
  · rw [partialD,partialD,(hg x hx).fderiv_eq,(hg x hx).eq_of_nhds]
  obtain ⟨c,hc⟩ := ha x hx
  have hd : partialR i m.a x = 0 := by rw [partialR,hc.fderiv_eq,fderiv_const_apply]; rfl
  rw [hd,zero_mul,zero_mul]

end Mask
end Rotating.Energy
#print axioms Rotating.Energy.Mask.local_flow
