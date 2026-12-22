import TraceMatch
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

noncomputable section
namespace Rotating.TraceReader
open MeasureTheory Filter Set Topology FPW
open scoped Real ENNReal

local instance : Fact (0 < (2:ℝ)*π) := ⟨by positivity⟩
abbrev Angle := AddCircle (2*π)
abbrev angular : Measure Angle := AddCircle.haarAddCircle
abbrev Angular := Lp ℂ 2 angular
abbrev CylinderData := Lp ℂ 2 ((volume : Measure ℝ).prod angular)
abbrev Radial := Lp Angular 2 (volume : Measure ℝ)

theorem norm_sq {X E : Type} [MeasurableSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure X} (f : Lp E 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

def sectionAt (f : CylinderData) (x : ℝ) : Angular := by
  classical
  exact if h : MemLp (fun t => f (x,t)) 2 angular then h.toLp _ else 0

theorem section_eq (f : CylinderData) :
    ∀ᵐ x : ℝ, ⇑(sectionAt f x) =ᵐ[angular] fun t => f (x,t) := by
  have h := (Lp.memLp f).aestronglyMeasurable
  filter_upwards [h.prodMk_left,((memLp_two_iff_integrable_sq_norm h).mp
    (Lp.memLp f)).prod_right_ae] with x hx hi
  have hm := (memLp_two_iff_integrable_sq_norm hx).mpr hi
  rw [sectionAt,dif_pos hm]
  exact hm.coeFn_toLp

theorem measurable_section (f : CylinderData) :
    AEStronglyMeasurable (sectionAt f) volume := by
  let u := fun (j : ℤ) (x : ℝ) => fourierCoeff (fun t : Angle => f (x,t)) j
  have hu (j : ℤ) : AEStronglyMeasurable (u j) volume := by
    have h : AEStronglyMeasurable (fun p : ℝ × Angle => fourier (-j) p.2 • f p)
        ((volume : Measure ℝ).prod angular) :=
      ((fourier (-j) (T := 2*π)).continuous.comp continuous_snd).aestronglyMeasurable.smul
        (Lp.memLp f).aestronglyMeasurable
    exact h.integral_prod_right'
  let b := fun j x => u j x • (fourierLp 2 j : Angular)
  apply aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset ℤ))
    (f := fun s => ∑ j ∈ s, b j)
  · exact fun s => Finset.aestronglyMeasurable_sum s fun j _ => (hu j).smul_const _
  · filter_upwards [section_eq f] with x hx
    have he (j : ℤ) : u j x = fourierCoeff (sectionAt f x) j := by
      apply integral_congr_ae
      filter_upwards [hx] with t ht
      rw [ht]
    simpa only [Finset.sum_apply,b,he] using
      (show Tendsto (fun s : Finset ℤ =>
        ∑ j ∈ s, fourierCoeff (sectionAt f x) j • (fourierLp 2 j : Angular))
        atTop (𝓝 (sectionAt f x)) from hasSum_fourier_series_L2 (sectionAt f x))

theorem section_sq (f : CylinderData) :
    (fun x => ‖sectionAt f x‖^2) =ᵐ[volume] fun x => ∫ t, ‖f (x,t)‖^2 ∂angular := by
  filter_upwards [section_eq f] with x hx
  rw [norm_sq]
  apply integral_congr_ae
  filter_upwards [hx] with t ht
  rw [ht]

theorem section_mem (f : CylinderData) : MemLp (sectionAt f) 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm (measurable_section f)).mpr
  exact (((memLp_two_iff_integrable_sq_norm (Lp.memLp f).aestronglyMeasurable).mp
    (Lp.memLp f)).integral_prod_left).congr (section_sq f).symm

def radial (f : CylinderData) : Radial := (section_mem f).toLp _

theorem radial_eq (f : CylinderData) :
    ∀ᵐ x : ℝ, ⇑(radial f x) =ᵐ[angular] fun t => f (x,t) := by
  filter_upwards [(section_mem f).coeFn_toLp,section_eq f] with x hx h
  unfold radial
  rw [hx]
  exact h

theorem norm_radial (f : CylinderData) : ‖radial f‖ = ‖f‖ := by
  have h : ‖radial f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [norm_sq,norm_sq, integral_prod (fun z => ‖f z‖^2)
      ((memLp_two_iff_integrable_sq_norm (Lp.memLp f).aestronglyMeasurable).mp (Lp.memLp f))]
    apply integral_congr_ae
    filter_upwards [radial_eq f] with x hx
    rw [norm_sq]
    apply integral_congr_ae
    filter_upwards [hx] with t ht
    rw [ht]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

def split : CylinderData →ₗᵢ[ℝ] Radial where
  toFun := radial
  map_add' := by
    intro f g
    apply Lp.ext
    filter_upwards [radial_eq (f+g),radial_eq f,radial_eq g,
      Lp.coeFn_add (radial f) (radial g),Measure.ae_ae_of_ae_prod (Lp.coeFn_add f g)]
      with x h hf hg he he'
    change radial (f+g) x = (radial f + radial g) x
    rw [he,Pi.add_apply]
    apply Lp.ext
    filter_upwards [h,hf,hg,he',Lp.coeFn_add (radial f x) (radial g x)]
      with t h1 h2 h3 h4 h5
    rw [h1,h5,Pi.add_apply,h2,h3]
    exact h4
  map_smul' := by
    intro c f
    apply Lp.ext
    filter_upwards [radial_eq (c • f),radial_eq f,Lp.coeFn_smul c (radial f),
      Measure.ae_ae_of_ae_prod (Lp.coeFn_smul c f)] with x h hf he he'
    change radial (c • f) x = (c • radial f) x
    rw [he,Pi.smul_apply]
    apply Lp.ext
    filter_upwards [h,hf,he',Lp.coeFn_smul c (radial f x)] with t h1 h2 h3 h4
    rw [h1,h4,Pi.smul_apply,h2]
    exact h3
  norm_map' := norm_radial

def harmonics : Angular →L[ℝ] StripEndpoint :=
  ((@fourierBasis (2*π) _).repr.toContinuousLinearEquiv.toContinuousLinearMap).restrictScalars ℝ

abbrev ModeData := Lp StripEndpoint 2 (volume : Measure ℝ)

def analyze : CylinderData →L[ℝ] ModeData :=
  (harmonics.compLpL 2 volume).comp split.toContinuousLinearMap

theorem analyze_eq (f : CylinderData) :
    ∀ᵐ x : ℝ, ∀ j, analyze f x j = fourierCoeff (fun t : Angle => f (x,t)) j := by
  filter_upwards [radial_eq f, harmonics.coeFn_compLpL (radial f)] with x hx he
  intro j
  change (harmonics.compLpL 2 volume) (radial f) x j = _
  rw [he]
  change (@fourierBasis (2*π) _).repr (radial f x) j = _
  rw [fourierBasis_repr]
  apply integral_congr_ae
  filter_upwards [hx] with t ht
  rw [ht]

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000

def cutoffWeight (T : ℝ) (a : ℝ → ℝ) (h : Monotone a) :
    MemLp ((Ioo 0 T).indicator a) 2 volume :=
  (memLp_indicator_iff_restrict measurableSet_Ioo).mpr
    (((h.monotoneOn (Icc (0:ℝ) T)).memLp_isCompact isCompact_Icc).mono_measure
      (Measure.restrict_mono Ioo_subset_Icc_self le_rfl))

def weightModes (T : ℝ) (a : ℝ → ℝ) (h : Monotone a) : ModeData →L[ℝ] Source :=
  (ContinuousLinearMap.lsmul ℝ ℝ (E := StripEndpoint)).holderL volume 2 2 1
    ((cutoffWeight T a h).toLp _)

theorem weight_eq (T : ℝ) (a : ℝ → ℝ) (h : Monotone a) (f : ModeData) :
    ⇑(weightModes T a h f) =ᵐ[volume] (Ioo 0 T).indicator (fun x => a x • f x) := by
  have hh : ⇑(weightModes T a h f) =ᵐ[volume] fun x =>
      (cutoffWeight T a h).toLp _ x • f x :=
    (ContinuousLinearMap.lsmul ℝ ℝ (E := StripEndpoint)).coeFn_holder _ _
  filter_upwards [hh,(cutoffWeight T a h).coeFn_toLp] with x he hx
  rw [he,hx]
  by_cases hm : x ∈ Ioo 0 T <;> simp [hm]

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]

def readCylinder (T : ℝ) (V D : H →L[ℝ] CylinderData) : H →L[ℝ] Source × Source :=
  let C := weightModes T (fun _ => 1) monotone_const
  let B := weightModes T id monotone_id
  ((C.comp (analyze.comp V)) + (B.comp (analyze.comp D))).prod (C.comp (analyze.comp D))

/-- Only the field and its first radial derivative on the open strip are
used. Neither of the L² representatives is evaluated on a terminal circle. -/
theorem represents {T : ℝ} (V D : H →L[ℝ] CylinderData) (v : H)
    (r d : ℝ → StripEndpoint) (hc : ContinuousOn r (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt r (d t) t)
    (hv : ∀ᵐ x : ℝ, x ∈ Ioo 0 T → ∀ j,
      fourierCoeff (fun t : Angle => V v (x,t)) j = r x j)
    (hd' : ∀ᵐ x : ℝ, x ∈ Ioo 0 T → ∀ j,
      fourierCoeff (fun t : Angle => D v (x,t)) j = d x j) :
    RepresentsPath (T := T) (readCylinder T V D) v r := by
  let C := weightModes T (fun _ => 1) monotone_const
  let B := weightModes T id monotone_id
  let u := analyze (V v)
  let w := analyze (D v)
  have hu : ∀ᵐ x : ℝ, x ∈ Ioo 0 T → u x = r x := by
    filter_upwards [analyze_eq (V v),hv] with x h h' hx
    exact lp.ext (funext fun j => (h j).trans (h' hx j))
  have hw : ∀ᵐ x : ℝ, x ∈ Ioo 0 T → w x = d x := by
    filter_upwards [analyze_eq (D v),hd'] with x h h' hx
    exact lp.ext (funext fun j => (h j).trans (h' hx j))
  refine ⟨hc,(Ioo 0 T).indicator (fun x => r x + x • d x),
    (Ioo 0 T).indicator d,?_,?_,?_,?_⟩
  · change ⇑(C u + B w) =ᵐ[volume] _
    filter_upwards [Lp.coeFn_add (C u) (B w),weight_eq T (fun _ => 1) monotone_const u,
      weight_eq T id monotone_id w,hu,hw] with x h h₁ h₂ h₃ h₄
    rw [h,Pi.add_apply]
    unfold C B
    rw [h₁,h₂]
    by_cases hx : x ∈ Ioo 0 T
    · simp [hx,h₃ hx,h₄ hx]
    · simp [hx]
  · change ⇑(C w) =ᵐ[volume] _
    filter_upwards [weight_eq T (fun _ => 1) monotone_const w,hw] with x h h'
    unfold C
    rw [h]
    by_cases hx : x ∈ Ioo 0 T
    · simp [hx,h' hx]
    · simp [hx]
  · intro t ht
    rw [indicator_of_mem ht]
    have h := (hasDerivAt_id t).smul (hd t ht)
    rw [id_eq,one_smul,add_comm] at h
    exact h
  · intro t ht
    rw [indicator_of_mem ht]
    exact hd t ht

end Rotating.TraceReader
#print axioms Rotating.TraceReader.analyze_eq

#print axioms Rotating.TraceReader.represents
