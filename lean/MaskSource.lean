import MaskRegion
noncomputable section
namespace Rotating.Energy
open Set MeasureTheory Filter Topology SchwartzMap Weak
open scoped RealInnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096

def Ptest (f : Smooth) : Smooth := -(diff 0 (diff 0 f) + diff 1 (diff 1 f)) - f

theorem diff_apply (f : Smooth) (i : Fin 2) : ⇑(diff i f) = partialD i f := by
  ext x
  exact lineDerivOp_apply_eq_fderiv _ _ _

theorem Ptest_apply (f : Smooth) (x : Plane) : Ptest f x = -lap f x - f x := by
  simp only [Ptest,sub_apply,neg_apply,add_apply,diff_apply]
  change -(partialD 0 (partialD 0 f) x + partialD 1 (partialD 1 f) x) - f x =
    -(∑ i, partialD i (partialD i f) x) - f x
  rw [Fin.sum_univ_two]

variable {Ω V : Set Plane}
theorem smooth_weak (f : Smooth) (hf : tsupport f ⊆ Ω) (v : H Ω) :
    helm Ω (ofSmooth f hf) v = ⟪value (Ptest f),restrictValue Ω v⟫ := by
  rw [helm_apply,Fin.sum_univ_two]
  change ⟪value (diff 0 f),derivative Ω 0 v⟫ + ⟪value (diff 1 f),derivative Ω 1 v⟫ -
    ⟪value f,restrictValue Ω v⟫ = _
  rw [weak_derivative,weak_derivative,Ptest,map_sub,map_neg,map_add,inner_sub_left,
    inner_neg_left,inner_add_left,neg_add]
  rfl

namespace Mask
variable (m : Mask)

def source (f : Smooth) : Smooth := Ptest (m.act f) - m.act (Ptest f)
def wave : Wave 2 := fun x => (m.a x : ℂ)

theorem wave_smooth : ContDiff ℝ 2 m.wave :=
  Complex.ofRealCLM.contDiff.comp (m.smooth.of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤)))

theorem source_eq (f : Smooth) : ⇑(m.source f) = cutSource m.wave f := by
  have he : ⇑(m.act f) = m.wave * (f : Plane → ℂ) := by
    funext x
    rw [act_apply,Complex.real_smul]
    rfl
  funext x
  rw [source,sub_apply,Ptest_apply,he,lap_prod_at m.wave_smooth.contDiffAt
    (f.smooth 2).contDiffAt,act_apply,Ptest_apply,Complex.real_smul,Pi.mul_apply]
  unfold wave
  ring

theorem act_value (f : Smooth) : value (m.act f) = multiply m.A (value f) := by
  exact (congrArg (fun b : Bundle => b none) (m.prod_graph f)).symm

theorem smooth_bracket (h : Ω ∩ tsupport m.a ⊆ V) (k : V ∩ tsupport m.a ⊆ Ω)
    (f : Smooth) (hf : tsupport f ⊆ Ω) (v : H V) :
    m.bracket Ω V (ofSmooth f hf) v = ⟪value (m.source f), restrictValue V v⟫ := by
  have hw := m.weak_product h k (ofSmooth f hf) v
  rw [cut_smooth,smooth_weak,smooth_weak,cut_val,← symmetric,← act_value] at hw
  rw [source,map_sub,inner_sub_left,hw,add_sub_cancel_left]

theorem swap (u : H Ω) (v : H V) :
    m.bracket Ω V u v = -m.bracket V Ω v u := by
  rw [bracket_apply,bracket_apply,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [neg_sub,symmetric (m.D i) (restrictValue Ω u),symmetric (m.D i) (derivative Ω i u),
    real_inner_comm (multiply (m.D i) (derivative V i v)),
    real_inner_comm (multiply (m.D i) (restrictValue V v))]

def Away (K : Set Plane) := ∀ x ∉ K, ∃ c : ℝ, m.a =ᶠ[𝓝 x] fun _ => c

theorem support_source {K : Set Plane} (hk : IsClosed K) (ha : m.Away K) (f : Smooth) :
    tsupport (m.source f) ⊆ K := by
  apply closure_minimal _ hk
  intro x hx
  by_contra hn
  obtain ⟨c,hc⟩ := ha x hn
  have hw : m.wave =ᶠ[𝓝 x] fun _ => (c : ℂ) := by
    filter_upwards [hc] with y hy
    exact congrArg Complex.ofReal hy
  exact hx (by rw [m.source_eq]; exact local_constant_source hw f)

end Mask
end Rotating.Energy
#print axioms Rotating.Energy.Mask.smooth_bracket
