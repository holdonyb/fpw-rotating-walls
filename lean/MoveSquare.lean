import MoveMeasure
noncomputable section
namespace Rotating.Energy.Coordinates
open Set Filter Topology Metric MeasureTheory Shell Weak Mask
open scoped RealInnerProductSpace ENNReal
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 65000
set_option synthInstance.maxSize 4096

namespace ProperMove
variable {F : Plane ≃ₜ Plane} (h : ProperMove F)

theorem pull_exists (h : ProperMove F) : ∃ L : Square →L[ℝ] Square,
    ∀ f : Square, ⇑(L f) =ᵐ[volume] (⇑f ∘ F) := by
  obtain ⟨C,hc,hf,hd⟩ := h.density
  have m (f : Square) : MemLp f 2 (Measure.map F volume) :=
    ((Lp.memLp f).smul_measure hf).mono_measure hd
  have hm (f : Square) : MemLp (⇑f ∘ F) 2 volume :=
    (memLp_map_measure_iff (m f).aestronglyMeasurable F.continuous.measurable.aemeasurable).mp (m f)
  let l := fun f => (hm f).toLp _
  have he (f : Square) : ⇑(l f) =ᵐ[volume] (⇑f ∘ F) := (hm f).coeFn_toLp
  let B : Square →ₗ[ℝ] Square := {
    toFun := l
    map_add' := by
      intro f g
      apply Lp.ext
      filter_upwards [he (f+g),Lp.coeFn_add (l f) (l g),he f,he g,
        pull_ae h.back (Lp.coeFn_add f g)] with x hx h₀ h₁ h₂ h₃
      rw [hx,h₀,Pi.add_apply,h₁,h₂]
      exact h₃
    map_smul' := by
      intro c f
      apply Lp.ext
      filter_upwards [he (c • f),Lp.coeFn_smul c (l f),he f,
        pull_ae h.back (Lp.coeFn_smul c f)] with x hx h₀ h₁ h₂
      change l (c • f) x = (c • l f) x
      rw [hx,h₀,Pi.smul_apply,h₁]
      exact h₂ }
  have bound (f : Square) : ‖B f‖ ≤ (C ^ (1/(2:ℝ≥0∞)).toReal).toReal * ‖f‖ := by
    change ‖(hm f).toLp _‖ ≤ _
    rw [Lp.norm_toLp,
      ← eLpNorm_map_measure (m f).aestronglyMeasurable F.continuous.measurable.aemeasurable,
      Lp.norm_def,← ENNReal.toReal_mul]
    apply ENNReal.toReal_mono (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hf) (Lp.memLp f).2.ne)
    exact (eLpNorm_mono_measure f hd).trans_eq
      (eLpNorm_smul_measure_of_ne_zero hc f 2 volume)
  exact ⟨B.mkContinuous _ bound,he⟩

def read (h : ProperMove F) : Square →L[ℝ] Square := h.pull_exists.choose

theorem read_eq (f : Square) : ⇑(h.read f) =ᵐ[volume] (⇑f ∘ F) := h.pull_exists.choose_spec f

def D (h : ProperMove F) (i j : Fin 2) : Coef := (h.coeff i j).choose

theorem component (i j : Fin 2) (f : Square) :
    ⇑(multiply (h.D i j) (h.read f)) =ᵐ[volume] fun x => mat F x i j • f (F x) := by
  filter_upwards [multiply_ae (h.D i j) (h.read f),h.read_eq f,
    (h.coeff i j).choose_spec] with x he hf hc
  change h.D i j x = mat F x i j at hc
  rw [he,hc,hf,Function.comp_apply]

def entry : Option (Fin 2) → Bundle →L[ℝ] Square
  | none => h.read.comp (slot none)
  | some j => ((multiply (h.D 0 j)).comp h.read).comp (slot (some 0)) +
    ((multiply (h.D 1 j)).comp h.read).comp (slot (some 1))

def bundle := Incident.pack.comp (ContinuousLinearMap.pi h.entry)

theorem slope (u : Bundle) (j : Fin 2) : ⇑(h.bundle u (some j)) =ᵐ[volume]
    fun x => mat F x 0 j • u (some 0) (F x) + mat F x 1 j • u (some 1) (F x) := by
  exact (Lp.coeFn_add _ _).trans ((h.component 0 j (u (some 0))).add
    (h.component 1 j (u (some 1))))

end ProperMove
end Rotating.Energy.Coordinates
#print axioms Rotating.Energy.Coordinates.ProperMove.pull_exists
#print axioms Rotating.Energy.Coordinates.ProperMove.slope
