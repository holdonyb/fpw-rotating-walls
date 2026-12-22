import TraceZero
noncomputable section
namespace Rotating.TraceReader.Coordinates
open MeasureTheory Energy Filter Set FPW Circle Energy.Coordinates Incident
open scoped Real ENNReal
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096
variable {Ω V Z : Set Plane} {A : Plane ≃ₜ Plane} {w : Wave 2} {μ τ : ℝ} {δ : Smooth}

theorem sound_soft {L : ℝ} (b : Coordinates (2*L)) (u : H Ω)
    {W : Type} [TopologicalSpace W] [CompactSpace W] {p : C(Plane,W)}
    {D : MatrixField} {a y : C(W,ℝ)} {l : Bundle}
    (hA : ContDiff ℝ 1 A) (hi : ContDiff ℝ 1 A.symm)
    (ha : Aligned A D) (hδ : HasCompactSupport ⇑δ)
    (hm : ∀ x ∈ tsupport ⇑δ, a (p x) = A x 0 ∧ y (p x) = A x 1)
    (hc : consistent p (graph δ) μ τ D a y l)
    (op : IsOpen V) (ho : IsOpen Z) (hZ : MapsTo A Z V)
    (hsw : ContDiffOn ℝ (↑(⊤:ℕ∞)) w V)
    (hw : ⇑((u.val + l : Bundle) none) ∘ A.symm =ᵐ[volume.restrict V] w)
    (d : ℝ × Angle → Plane) (col : Collar b Ω d)
    (hz : ∀ z ∈ band (2*L), b.P z ∈ Z)
    (neg : ∀ t : ℝ, δ (b.P (0,t)) = -1)
    (cont : ContinuousOn (fun z : ℝ × ℝ => w (A (b.P (z.1,z.2)))) (closedRegion (2*L))) :
    ∀ t : ℝ, let q := A (b.P (0,t))
             incidentValue μ τ (q 0) (q 1) + w q = 0 := by
  obtain ⟨_,hl⟩ := lift_graph hA ha hδ hm hc
  have hv := total_value u l hi op hZ hl hw
  have hpos (x) (hx : x ∈ tsupport ⇑δ) : 0 < 1+τ*A x 1 := by
    rw [← (hm x hx).2]
    exact hc.1 _
  let G := w ∘ A - liftWave A μ τ δ
  have hls : ContDiff ℝ 1 (liftWave A μ τ δ) := lift_smooth hA hpos
  have hg : ContDiffOn ℝ 1 G Z :=
    ((hsw.of_le (WithTop.coe_le_coe.mpr (le_top : (1:ℕ∞) ≤ ⊤))).comp hA.contDiffOn hZ).sub
      hls.contDiffOn
  have hdiff (x) (hx : x ∈ Z) := (hg.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
  let U : Function2 := fun x t => G (b.P (x,t))
  let D' : Function2 := fun x t => fderiv ℝ G (b.P (x,t)) (d (x,t))
  have hu : ContinuousOn (Function.uncurry U) (closedRegion (2*L)) :=
    cont.sub (hls.continuous.comp_continuousOn col.cont)
  have hd : ContinuousOn (Function.uncurry D') (region (2*L)) := by
    have hp := col.cont.mono (Set.prod_mono Ioo_subset_Icc_self (Subset.refl _))
    have hf : ContinuousOn (fderiv ℝ G) Z :=
      fun x hx => ((hg.contDiffAt (ho.mem_nhds hx)).continuousAt_fderiv (by simp)).continuousWithinAt
    exact (hf.comp hp (fun z h => hz (z.1,z.2) h)).clm_apply col.velocity
  have hx (x) (hx : x ∈ Ioo 0 (2*L)) (t : ℝ) : HasDerivAt (fun y => U y t) (D' x t) x :=
    (hdiff _ (hz (x,t) ⟨hx,trivial⟩)).hasFDerivAt.comp_hasDerivAt x
      (col.radial (x,t) ⟨hx,trivial⟩)
  have hper (x) (_ : x ∈ Icc 0 (2*L)) : Function.Periodic (U x) (2*π) := by
    intro t
    simp [U,Angle]
  obtain ⟨r,hr,he⟩ := physical Ω b u G Z d hz col.speed col.radial hdiff hv
    (gradient_on u ho hg ((ae_restrict_iff' ho.measurableSet).mpr hv))
    hu hd hx hper (fun _ _ _ => rfl)
  have hz' : (0:ℝ) ∈ Icc 0 (2*L) := ⟨le_rfl,col.pos.le⟩
  intro t
  have H := zero_wall col hr (U := U) (continuous_slice hu hz') (hper _ hz') (he _ hz') t
  simp only [U,G,Pi.sub_apply,Function.comp_apply,liftWave,neg,mul_neg_one,sub_neg_eq_add] at H
  exact (add_comm _ _).trans H

end Rotating.TraceReader.Coordinates
#print axioms Rotating.TraceReader.Coordinates.sound_soft
