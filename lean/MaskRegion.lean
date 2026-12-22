import EnergyMask
noncomputable section
namespace Rotating.Energy.Mask
open MeasureTheory Set Metric Weak Shell Filter Topology
open scoped RealInnerProductSpace ComplexConjugate
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096

variable (m : Mask) {Ω V K : Set Plane} {a : ℝ}

def Flat (K : Set Plane) (a : ℝ) := ∀ x ∈ K, m.a =ᶠ[𝓝 x] fun _ => a

theorem cut_region (h : Ω ∩ tsupport m.a ⊆ V) (hk : IsCompact K)
    (ha : m.Flat K a) (u : H Ω) :
    ∀ᵐ z : K ∂area K, restrictValue V (m.cut h u) z.val = a • restrictValue Ω u z.val ∧
      ∀ i, derivative V i (m.cut h u) z.val = a • derivative Ω i u z.val := by
  have H (i : Fin 2) : ∀ᵐ z : K ∂area K,
      derivative V i (m.cut h u) z.val = a • derivative Ω i u z.val := by
    rw [cut_grad]
    filter_upwards [lift_ae hk (Lp.coeFn_add (multiply m.A (derivative Ω i u))
        (multiply (m.D i) (restrictValue Ω u))),
      lift_ae hk (m.mul_val (derivative Ω i u)), lift_ae hk (m.mul_slope i (restrictValue Ω u))]
        with z h1 h2 h3
    have hd : partialR i m.a z.val = 0 := by
      unfold partialR
      rw [(ha z.val z.property).fderiv_eq, fderiv_const_apply]
      rfl
    rw [h1,Pi.add_apply,h2,h3,hd,zero_smul,add_zero,(ha z.val z.property).eq_of_nhds]
  rw [cut_val]
  filter_upwards [lift_ae hk (m.mul_val (restrictValue Ω u)),ae_all_iff.mpr H] with z hv hd
  exact ⟨hv.trans (congrArg (fun b : ℝ => b • restrictValue Ω u z.val)
    (ha z.val z.property).eq_of_nhds),hd⟩

theorem read_zero (h : Ω ∩ tsupport m.a ⊆ V) (hk : IsCompact K)
    (ha : m.Flat K 0) (u : H Ω) :
    read hk (restrictValue V (m.cut h u)) = 0 := by
  apply Lp.ext
  filter_upwards [take1_eq hk (restrictValue V (m.cut h u)), m.cut_region h hk ha u,
    (Lp.coeFn_zero ℂ 1 (area K))] with z h1 h2 h3
  exact h1.trans (h2.1.trans ((zero_smul ℝ _).trans h3.symm))

variable [CompactSpace K]
theorem localized (h : Ω ∩ tsupport m.a ⊆ V) (hk : IsCompact K)
    (ha : m.Flat K a) (u : H Ω) (c : Coeff K) (v : C(K,ℂ)) :
    weakSource c (tests V hk) v (m.cut h u) = a * weakSource c (tests Ω hk) v u := by
  rw [weak_action,weak_action,← Complex.re_ofReal_mul,← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards [test_ae V hk (m.cut h u),test_ae Ω hk u,m.cut_region h hk ha u]
    with z h1 h2 he
  rw [h1.1,h1.2.1,h1.2.2,h2.1,h2.2.1,h2.2.2,he.1,he.2 0,he.2 1]
  simp only [Complex.real_smul,map_mul,Complex.conj_ofReal]
  ring

theorem source_zero (h : Ω ∩ tsupport m.a ⊆ V) (hk : IsCompact K)
    (ha : m.Flat K 0) (u : H Ω) (c : Coeff K) (v : C(K,ℂ)) :
    weakSource c (tests V hk) v (m.cut h u) = 0 := by
  rw [m.localized h hk ha,zero_mul]

theorem source_one (h : Ω ∩ tsupport m.a ⊆ V) (hk : IsCompact K)
    (ha : m.Flat K 1) (u : H Ω) (c : Coeff K) (v : C(K,ℂ)) :
    weakSource c (tests V hk) v (m.cut h u) = weakSource c (tests Ω hk) v u := by
  rw [m.localized h hk ha,one_mul]

end Rotating.Energy.Mask
#print axioms Rotating.Energy.Mask.localized
