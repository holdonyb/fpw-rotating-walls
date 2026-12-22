import RingField
import AxisSlice
noncomputable section
namespace Rotating.Energy.Mask
open Set MeasureTheory Filter Topology Shell Weak Metric
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096
variable {Ω K V : Set Plane}

def cutoff {a : Plane → ℝ} (hc : ContDiff ℝ (↑(⊤:ℕ∞)) a)
    (hs : HasCompactSupport a) : Mask where
  a := a
  smooth := hc
  growth := hs.hasTemperateGrowth hc
  bounded := hc.continuous.memLp_top_of_hasCompactSupport hs volume
  boundedD i := by
    have hd : Continuous (partialR i a) :=
      ((contDiff_infty.mp hc 1).continuous_fderiv_apply (by simp)).comp
        (continuous_id.prodMk continuous_const)
    exact hd.memLp_top_of_hasCompactSupport (hs.fderiv_apply ℝ _) volume

theorem band_cut {a b c d : ℝ} (ha : 0 < a) (hac : a < c)
    (hcd : c ≤ d) (hdb : d < b) :
    ∃ k : Mask, HasCompactSupport k.a ∧ tsupport k.a ⊆ annulus a b ∧
      k.Flat (annulus c d) 1 := by
  let i : ContDiffBump (0:Plane) := ⟨a,(a+c)/2,ha,by linarith⟩
  let o : ContDiffBump (0:Plane) := ⟨(d+b)/2,b,by linarith,by linarith⟩
  have hs := o.hasCompactSupport.mul_right (f' := (up i).a)
  let k := cutoff (o.contDiff.mul (up i).smooth) hs
  refine ⟨k,hs,closure_minimal ?_ (compact_annulus a b).isClosed,?_⟩
  · intro x hx
    change o x * (up i).a x ≠ 0 at hx
    constructor
    · by_contra! h
      exact hx (by rw [(up_inside i (by rwa [dist_zero_right])).eq_of_nhds,mul_zero])
    by_contra! h
    have hz : o x = 0 := (down_outside o (by rwa [dist_zero_right])).eq_of_nhds
    exact hx (by rw [hz,zero_mul])
  intro x hx
  have h1 : i.rOut < dist x 0 := by
    rw [dist_zero_right]
    change (a+c)/2 < ‖x‖
    linarith [show c ≤ ‖x‖ from hx.1]
  have h2 : dist x 0 < o.rIn := by
    rw [dist_zero_right]
    change ‖x‖ < (d+b)/2
    linarith [show ‖x‖ ≤ d from hx.2]
  filter_upwards [up_outside i h1,down_inside o h2] with y hy hy'
  change (down o).a y * (up i).a y = 1
  rw [hy,hy',mul_one]

theorem local_source (m k : Mask) (hk : IsCompact K) [CompactSpace K] (hv : MeasurableSet V)
    (hs : HasCompactSupport k.a) (ht : tsupport k.a ⊆ V) (hf : k.Flat K 1)
    (u : H Ω) (w : Wave 2) (hw : ∀ x ∈ V, ContDiffAt ℝ (↑(⊤:ℕ∞)) w x)
    (he : ⇑(restrictValue Ω u) =ᵐ[volume.restrict V] w) :
    ∀ᵐ z : K ∂area K, comm (m.coef K) (data Ω hk) u z = cutSource m.wave w z.val := by
  let G := k.a • w
  have hg : ContDiff ℝ (↑(⊤:ℕ∞)) G := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ tsupport k.a
    · exact k.smooth.contDiffAt.smul (hw x (ht hx))
    apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport k.a).isOpen_compl.mem_nhds hx] with y hy
    change k.a y • w y = 0
    rw [image_eq_zero_of_notMem_tsupport hy,zero_smul]
  have hG : HasCompactSupport G := hs.smul_right
  let g : Smooth := hG.toSchwartzMap hg
  let t := k.cut (V := univ) (Ω := Ω) (subset_univ _)
  have ht' : t u = ofSmooth g (subset_univ _) := by
    apply value_injective
    change multiply k.A (restrictValue Ω u) = value g
    apply Lp.ext
    filter_upwards [k.mul_val (restrictValue Ω u),value_ae g,(ae_restrict_iff' hv).mp he]
      with y h1 h2 h3
    rw [h1,h2]
    change k.a y • restrictValue Ω u y = k.a y • w y
    by_cases hy : y ∈ tsupport k.a
    · rw [h3 (ht hy)]
    rw [image_eq_zero_of_notMem_tsupport hy,zero_smul,zero_smul]
  have h := k.cut_region (V := univ) (subset_univ _) hk hf u
  rw [show k.cut (V := univ) (Ω := Ω) (subset_univ _) = t from rfl,ht'] at h
  have hi (i : Fin 2) : ∀ᵐ z : K ∂area K,
      (read hk) (derivative Ω i u) z = partialD i w z.val := by
    have heq := lift_ae hk (value_ae (diff i g))
    simp only [diff_apply] at heq
    filter_upwards [h,heq,take1_eq hk (derivative Ω i u)] with z h1 h2 h3
    have h4 : ⇑g =ᶠ[𝓝 z.val] w := by
      filter_upwards [hf z.val z.property] with x hx
      change k.a x • w x = w x
      rw [hx,one_smul]
    have h5 := h1.2 i
    rw [one_smul] at h5
    exact h3.trans (h5.symm.trans (h2.trans (by rw [partialD,partialD,h4.fderiv_eq])))
  filter_upwards [comm_ae (m.coef K) (data Ω hk) u,h,lift_ae hk (value_ae g),
    take1_eq hk (restrictValue Ω u),hi 0,hi 1] with z h0 h1 h2 h3 h4 h5
  have h6 := h1.1
  rw [one_smul] at h6
  have h7 : g z.val = w z.val := by
    change k.a z.val • w z.val = w z.val
    rw [(hf z.val z.property).eq_of_nhds,one_smul]
  have h8 : (read hk) (restrictValue Ω u) z = w z.val := h3.trans (h6.symm.trans (h2.trans h7))
  rw [h0,cutSource,Fin.sum_univ_two,← add_assoc]
  simp only [data,ContinuousLinearMap.comp_apply,h8,h4,h5]
  rfl

theorem complementary (m : Mask) (x : Plane) (w : Wave 2) :
    -cutSource (1-m.wave) w x = cutSource m.wave w x := by
  have h (i : Fin 2) : partialD i (1-m.wave) = -partialD i m.wave := by
    funext z
    unfold partialD
    change fderiv ℝ ((fun _ : Plane => (1:ℂ))-m.wave) z _ = _
    rw [((hasFDerivAt_const (𝕜 := ℝ) (1:ℂ) z).sub
      (m.wave_smooth.differentiable (by norm_num) z).hasFDerivAt).fderiv]
    simp
  have hl : lap (1-m.wave) x = -lap m.wave x := by
    change (∑ i, partialD i (partialD i (1-m.wave)) x) = -(∑ i, partialD i (partialD i m.wave) x)
    simp_rw [h,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp [partialD,fderiv_neg]
  simp only [cutSource,hl,h,Fin.sum_univ_two,Pi.neg_apply]
  ring

theorem scaled_source (m : Mask) (x : Plane) (A : ℂ) {v w : Wave 2}
    (hw : DifferentiableAt ℝ w x) (h : v =ᶠ[𝓝 x] fun z => A * w z) :
    cutSource m.wave v x = A * cutSource m.wave w x := by
  have he (i : Fin 2) : partialD i v x = A * partialD i w x := by
    unfold partialD
    rw [h.fderiv_eq,(hw.hasFDerivAt.const_mul A).fderiv]
    rfl
  simp only [cutSource,he,h.eq_of_nhds,Fin.sum_univ_two]
  ring
end Rotating.Energy.Mask
#print axioms Rotating.Energy.Mask.local_source
