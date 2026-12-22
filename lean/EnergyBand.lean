import EnergySpace
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
noncomputable section
namespace Rotating.Energy
open MeasureTheory Metric Filter Topology Set Weak
open scoped ENNReal
def area (K : Set Plane) : Measure K :=
  Measure.comap Subtype.val (volume : Measure Plane)

variable {K : Set Plane}

theorem subplane (hk : IsCompact K) :
    MeasurePreserving (Subtype.val : K → Plane) (area K) (volume.restrict K) :=
  measurePreserving_subtype_coe hk.measurableSet

theorem read1 (hk : IsCompact K) (f : Square) :
    MemLp (fun z : K => f z.val) 1 (area K) := by
  letI : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ];exact hk.measure_lt_top⟩
  exact (((Lp.memLp f).restrict K).mono_exponent (by norm_num : (1:ℝ≥0∞) ≤ 2)).comp_measurePreserving
    (subplane hk)

def take1 (hk : IsCompact K) (f : Square) : Lp ℂ 1 (area K) :=
  (read1 hk f).toLp _

theorem take1_eq (hk : IsCompact K) (f : Square) :
    ⇑(take1 hk f) =ᵐ[area K] fun z => f z.val := (read1 hk f).coeFn_toLp

theorem lift_ae (hk : IsCompact K) {p : Plane → Prop} (h : ∀ᵐ x, p x) :
    ∀ᵐ x : K ∂area K, p x.val :=
  (subplane hk).quasiMeasurePreserving.ae (ae_restrict_of_ae h)

def read (hk : IsCompact K) : Square →L[ℝ] Lp ℂ 1 (area K) := by
  let T : Square →ₗ[ℝ] Lp ℂ 1 (area K) := {
    toFun := take1 hk
    map_add' := by
      intro f g
      apply Lp.ext
      filter_upwards [take1_eq hk (f+g),Lp.coeFn_add (take1 hk f) (take1 hk g),
        take1_eq hk f,take1_eq hk g,lift_ae hk (Lp.coeFn_add f g)] with z h1 h2 h3 h4 h5
      change take1 hk (f+g) z = (take1 hk f + take1 hk g) z
      rw [h1,h2,h5,Pi.add_apply,Pi.add_apply,h3,h4]
    map_smul' := by
      intro c f
      apply Lp.ext
      filter_upwards [take1_eq hk (c • f),Lp.coeFn_smul c (take1 hk f),
        take1_eq hk f,lift_ae hk (Lp.coeFn_smul c f)] with z h1 h2 h3 h4
      change take1 hk (c • f) z = (c • take1 hk f) z
      rw [h1,h2,h4,Pi.smul_apply,Pi.smul_apply,h3] }
  let t : ℝ := 1/(1:ℝ≥0∞).toReal - 1/(2:ℝ≥0∞).toReal
  apply T.mkContinuous ((volume K ^ t).toReal)
  intro f
  change ‖(read1 hk f).toLp _‖ ≤ _
  have hf := ((Lp.memLp f).restrict K).aestronglyMeasurable
  have he := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1:ℝ≥0∞) ≤ 2) hf
  rw [Measure.restrict_apply_univ] at he
  rw [Lp.norm_toLp,Lp.norm_def,mul_comm,← ENNReal.toReal_mul]
  apply ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.memLp f).2.ne
    (ENNReal.rpow_ne_top_of_nonneg (by unfold t; norm_num) hk.measure_lt_top.ne))
  refine (le_of_eq (eLpNorm_comp_measurePreserving hf (subplane hk))).trans ?_
  exact he.trans (mul_le_mul_of_nonneg_right (eLpNorm_mono_measure f Measure.restrict_le_self) (by positivity))

def data (Ω : Set Plane) (hk : IsCompact K) : LocalData (H Ω) (area K) where
  val := (read hk).comp (restrictValue Ω)
  dx := (read hk).comp (derivative Ω 0)
  dy := (read hk).comp (derivative Ω 1)

def bar (K : Set Plane) := Complex.conjCLE.toContinuousLinearMap.compLpL 1 (area K)

def tests (Ω : Set Plane) (hk : IsCompact K) : LocalData (H Ω) (area K) where
  val := (bar K).comp (data Ω hk).val
  dx := (bar K).comp (data Ω hk).dx
  dy := (bar K).comp (data Ω hk).dy

end Rotating.Energy
#print axioms Rotating.Energy.data
