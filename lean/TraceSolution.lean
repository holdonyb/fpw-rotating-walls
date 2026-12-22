import TraceGradient
noncomputable section
namespace Rotating.TraceReader.Coordinates
open MeasureTheory Energy Filter Set FPW Circle Energy.Coordinates Incident
open scoped Real ENNReal
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096
variable {Ω V Z : Set Plane} {A : Plane ≃ₜ Plane} {w : Wave 2} {μ τ : ℝ} {δ : Smooth}

theorem total_value (u : H Ω) (l : Bundle) (hi : ContDiff ℝ 1 A.symm)
    (op : IsOpen V) (hz : MapsTo A Z V)
    (hl : ⇑(l none) =ᵐ[volume] liftWave A μ τ δ)
    (hw : ⇑((u.val + l : Bundle) none) ∘ A.symm =ᵐ[volume.restrict V] w) :
    ∀ᵐ z, z ∈ Z → restrictValue Ω u z = (w ∘ A - liftWave A μ τ δ) z := by
  filter_upwards [pull_ae hi ((ae_restrict_iff' op.measurableSet).mp hw),hl,
    Lp.coeFn_add (restrictValue Ω u) (l none)] with x hx hx' he h
  have H := hx (hz h)
  rw [Function.comp_apply,A.symm_apply_apply] at H
  change (restrictValue Ω u + l none) x = w (A x) at H
  rw [he,Pi.add_apply,hx'] at H
  exact eq_sub_iff_add_eq.mpr H

theorem physical_total {L : ℝ} (b : Coordinates (2*L)) (u : H Ω)
    {W : Type} [TopologicalSpace W] [CompactSpace W] {p : C(Plane,W)}
    {D : MatrixField} {a y : C(W,ℝ)} {l : Bundle}
    (hA : ContDiff ℝ 1 A) (hi : ContDiff ℝ 1 A.symm)
    (ha : Aligned A D) (hδ : HasCompactSupport ⇑δ)
    (hm : ∀ x ∈ tsupport ⇑δ, a (p x) = A x 0 ∧ y (p x) = A x 1)
    (hc : consistent p (graph δ) μ τ D a y l)
    (op : IsOpen V) (ho : IsOpen Z) (hZ : MapsTo A Z V)
    (hsw : ContDiffOn ℝ (↑(⊤:ℕ∞)) w V)
    (hw : ⇑((u.val + l : Bundle) none) ∘ A.symm =ᵐ[volume.restrict V] w)
    (neg : ∀ x ∈ Z, δ x = -1)
    (d : ℝ × Angle → Plane)
    (hz : ∀ z ∈ band (2*L), b.P z ∈ Z)
    (hs : ∀ i, ∀ᵐ z ∂StripMeasure, z ∈ band (2*L) → b.speed i z = d z i)
    (hp : ∀ z ∈ band (2*L), HasDerivAt (fun x => b.P (x,z.2)) (d z) z.1)
    {U Ux : Function2}
    (hu : ContinuousOn (Function.uncurry U) (closedRegion (2*L)))
    (hux : ContinuousOn (Function.uncurry Ux) (region (2*L)))
    (hu' : ∀ x ∈ Ioo 0 (2*L), ∀ t, HasDerivAt (fun y => U y t) (Ux x t) x)
    (hper : ∀ x ∈ Icc 0 (2*L), Function.Periodic (U x) (2*π))
    (he : ∀ x ∈ Ioo 0 (2*L), ∀ t : ℝ, let q := A (b.P (x,t));
      w q + incidentValue μ τ (q 0) (q 1) = U x t) :
    ∃ r, RepresentsPath (T := 2*L) (b.sources Ω) u r ∧
      ∀ x ∈ Icc 0 (2*L), ∀ j, r x j = mode U j x := by
  obtain ⟨_,hl⟩ := lift_graph hA ha hδ hm hc
  have hv := total_value u l hi op hZ hl hw
  have hpos (x) (hx : x ∈ tsupport ⇑δ) : 0 < 1+τ*A x 1 := by
    rw [← (hm x hx).2]
    exact hc.1 _
  let G := w ∘ A - liftWave A μ τ δ
  have hg : ContDiffOn ℝ 1 G Z :=
    ((hsw.of_le (WithTop.coe_le_coe.mpr (le_top : (1:ℕ∞) ≤ ⊤))).comp hA.contDiffOn hZ).sub
      (lift_smooth hA hpos).contDiffOn
  refine physical Ω b u G Z d hz hs hp (fun x hx => (hg.contDiffAt (ho.mem_nhds hx)).differentiableAt
    (by simp)) hv (gradient_on u ho hg ((ae_restrict_iff' ho.measurableSet).mpr hv))
    hu hux hu' hper ?_
  intro x hx t
  have he' := he x hx t
  have hm' : (x,(t : Angle)) ∈ band (2*L) := ⟨hx,trivial⟩
  simp only [G,Pi.sub_apply,Function.comp_apply,liftWave,neg _ (hz _ hm'),mul_neg_one,sub_neg_eq_add]
  exact he'

end Rotating.TraceReader.Coordinates
#print axioms Rotating.TraceReader.Coordinates.physical_total
