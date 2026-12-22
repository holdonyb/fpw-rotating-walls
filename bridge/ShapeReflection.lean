import ShapeLog

noncomputable section
namespace Rotating.Shape
open Set Filter Topology Metric FPW FPW.ModeBanach FPW.WarpCylinder FPW.CenterParameters
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096

abbrev LinearJet := ℂ →L[ℝ] Reader
def COne (f : ℂ → Reader) (d : ℂ → LinearJet) (S : Set ℂ) : Prop :=
  ContinuousOn d S ∧ ∀ z ∈ S, HasFDerivWithinAt f (d z) S z

variable {S B : Set ℂ} {f g : ℂ → Reader} {d e : ℂ → LinearJet}

theorem COne.congr (h : COne f d S) (hf : EqOn g f S) (hd : EqOn e d S) :
    COne g e S := by
  refine ⟨h.1.congr hd,fun z hz => ?_⟩
  rw [hd hz]
  exact (h.2 z hz).congr hf (hf hz)

theorem COne.glue (hs : IsClosed S) (hb : IsClosed B)
    (h1 : COne f d S) (h2 : COne f d B) : COne f d (S ∪ B) := by
  have all (A) (ha : IsClosed A) (h : COne f d A) (z) : HasFDerivWithinAt f (d z) A z := by
    by_cases hz : z ∈ A
    · exact h.2 z hz
    exact HasFDerivWithinAt.of_notMem_closure (by rwa [ha.closure_eq])
  exact ⟨h1.1.union_of_isClosed h2.1 hs hb,fun z _ => (all _ hs h1 z).union (all _ hb h2 z)⟩

theorem COne.local_smooth (h : COne f d S) {z : ℂ} (hz : S ∈ 𝓝 z) :
    ContDiffAt ℝ 1 f z := by
  apply contDiffAt_one_iff.mpr
  exact ⟨d,interior S,interior_mem_nhds.mpr hz,h.1.mono interior_subset,
    fun y hy => (h.2 y (interior_subset hy)).hasFDerivAt (mem_interior_iff_mem_nhds.mp hy)⟩

def project (r : ℝ) (z : ℂ) := (r/‖z‖ : ℝ) • z
def reflect (r : ℝ) (z : ℂ) := project r z + project r z - z

variable {r : ℝ} {z : ℂ}
theorem project_smooth (r : ℝ) (hz : z ≠ 0) : ContDiffAt ℝ 1 (project r) z :=
  (contDiffAt_const.div (contDiffAt_id.norm ℝ hz) (norm_ne_zero_iff.mpr hz)).smul contDiffAt_id

theorem project_norm (hr : 0 < r) (hz : z ≠ 0) : ‖project r z‖ = r := by
  rw [project,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hr (norm_pos_iff.mpr hz)),
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz)]

theorem reflect_norm (hz : z ≠ 0) (hr : ‖z‖ ≤ 2*r) : ‖reflect r z‖ = 2*r - ‖z‖ := by
  have hp := norm_pos_iff.mpr hz
  have he : reflect r z = ((2*r - ‖z‖)/‖z‖ : ℝ) • z := by
    rw [reflect,project,← add_smul,
      show (2*r - ‖z‖)/‖z‖ = r/‖z‖ + r/‖z‖ - 1 by field_simp;ring,sub_smul,one_smul]
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (sub_nonneg.mpr hr) hp.le),
    div_mul_cancel₀ _ hp.ne']

def Dπ (r : ℝ) (z : ℂ) := fderiv ℝ (project r) z
def Dρ (r : ℝ) (z : ℂ) := Dπ r z + Dπ r z - ContinuousLinearMap.id ℝ ℂ
def extension (r : ℝ) (z : ℂ) :=
  Q 0 (project r z) + Q 0 (project r z) - Q 0 (reflect r z)
def Dext (r : ℝ) (z : ℂ) : LinearJet :=
  let P := (dQ (project r z)).comp (Dπ r z)
  P + P - (dQ (reflect r z)).comp (Dρ r z)

/-- The values and all first derivatives agree on the seam. -/
theorem seam (hr : 0 < r) (hz : ‖z‖ = r) :
    extension r z = Q 0 z ∧ Dext r z = dQ z := by
  have hp : project r z = z := by rw [project,hz,div_self hr.ne',one_smul]
  have hρ : reflect r z = z := by rw [reflect,hp,add_sub_cancel_left]
  constructor
  · rw [extension,hp,hρ,add_sub_cancel_left]
  unfold Dext Dρ
  rw [hp,hρ]
  apply ContinuousLinearMap.ext
  intro v
  simp only [add_apply,sub_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
    map_sub,map_add]
  abel

theorem extension_smooth (hn : ∀ z ∈ S, z ≠ 0)
    (hp : MapsTo (project r) S ringSet) (hr : MapsTo (reflect r) S ringSet) :
    COne (extension r) (Dext r) S := by
  have cp : ContinuousOn (project r) S :=
    fun z hz => (project_smooth r (hn z hz)).continuousAt.continuousWithinAt
  have cr : ContinuousOn (reflect r) S := (cp.add cp).sub continuousOn_id
  have dp : ContinuousOn (Dπ r) S :=
    fun z hz => ((project_smooth r (hn z hz)).continuousAt_fderiv (by simp)).continuousWithinAt
  have dr : ContinuousOn (Dρ r) S := (dp.add dp).sub continuousOn_const
  have h := (dQ_cont.comp cp hp).clm_comp dp
  refine ⟨(h.add h).sub ((dQ_cont.comp cr hr).clm_comp dr),fun z hz => ?_⟩
  have p : HasFDerivWithinAt (project r) (Dπ r z) S z :=
    ((project_smooth r (hn z hz)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have t : HasFDerivWithinAt (reflect r) (Dρ r z) S z :=
    (p.add p).sub (hasFDerivWithinAt_id _ _)
  have q := (Q_deriv (hp hz)).comp z p hp
  exact (q.add q).sub ((Q_deriv (hr hz)).comp z t hr)

end Rotating.Shape
#print axioms Rotating.Shape.extension_smooth
#print axioms Rotating.Shape.seam
