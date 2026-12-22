import PullParts
noncomputable section
namespace Rotating.Energy.Coordinates
open Set MeasureTheory Filter Topology Metric Pull Meridian Mask
open scoped RealInnerProductSpace
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096
variable {Ω V : Set Plane} {F : Plane ≃ₜ Plane} {D : MatrixField}

def Aligned (F : Plane ≃ₜ Plane) (D : MatrixField) : Prop :=
  ∀ᵐ x, mat F x 0 0 = 1+D 0 0 x ∧ mat F x 0 1 = D 0 1 x ∧
    mat F x 1 0 = D 1 0 x ∧ mat F x 1 1 = 1+D 1 1 x

theorem abs_det (ha : Aligned F D) (hp : ∀ᵐ x, 0 < detAt D x) :
    ∀ᵐ x, J F x = detAt D x := by
  filter_upwards [ha,hp] with x hx h
  rw [J,jacobian,hx.1,hx.2.1,hx.2.2.1,hx.2.2.2]
  exact abs_of_pos h

theorem smooth_identity (hF : ContDiff ℝ 1 F) (hi : ContDiff ℝ 1 F.symm)
    (ha : Aligned F D) (hp : ∀ᵐ x, 0 < detAt D x) (f φ : Smooth) :
    ∀ᵐ x, (∑ i, ∑ j, ⟪metricAt D i j x • partialD j f x,partialD i (⇑φ ∘ F) x⟫) =
      J F x * flux (⇑f ∘ F.symm) φ (F x) := by
  let g := ⇑f ∘ F.symm
  have hg : ContDiff ℝ 1 g := (f.smooth 1).comp hi
  filter_upwards [ha,hp,abs_det ha hp] with x hx h h'
  have h0 := hF.differentiable (by simp) x
  have h1 (j : Fin 2) : partialD j f x =
      mat F x 0 j • partialD 0 g (F x) + mat F x 1 j • partialD 1 g (F x) := by
    have he : g ∘ F = ⇑f := by ext y; simp [g]
    exact he ▸ chain h0 (hg.differentiable (by simp) _) j
  have h2 := chain h0 ((φ.smooth 1).differentiable (by simp) (F x))
  simp only [Fin.sum_univ_two,h1,h2,hx.1,hx.2.1,hx.2.2.1,hx.2.2.2,h',flux]
  exact contract (a := 1+D 0 0 x) (b := D 0 1 x) (c := D 1 0 x) (d := 1+D 1 1 x)
    h.ne' _ _ _ _

theorem metric_acts (hp : ∀ᵐ x, 0 < detAt D x) (hd : IsUnit (detOp D)) (i j : Fin 2) :
    Acts (principalPart D i j) (metricAt D i j) :=
  principal_acts (identity_action.add (scalar_action (D 0 0))) (scalar_action (D 0 1))
    (scalar_action (D 1 0)) (identity_action.add (scalar_action (D 1 1))) hd
    (hp.mono fun _ h => h.ne') i j

def energy (D : MatrixField) (u : H univ) (t : H Ω) : ℝ :=
  ∑ i, ∑ j, ⟪principalPart D i j (derivative univ j u),derivative Ω i t⟫

theorem smooth_energy (hF : ContDiff ℝ 1 F) (hi : ContDiff ℝ 1 F.symm)
    (ha : Aligned F D) (hp : ∀ᵐ x, 0 < detAt D x) (hd : IsUnit (detOp D))
    (f φ : Smooth) (hs : HasCompactSupport ⇑φ) (t : H Ω)
    (ht : ∀ i, ⇑(derivative Ω i t) =ᵐ[volume] partialD i (⇑φ ∘ F)) :
    energy D (ofSmooth f (subset_univ _)) t =
      ∫ x, ⟪f x,J F x • (Ptest φ + φ : Smooth) (F x)⟫ := by
  let u := ofSmooth f (subset_univ _)
  let b := fun i j => principalPart D i j (derivative univ j u)
  have he (i j : Fin 2) : ∀ᵐ x, b i j x = metricAt D i j x • partialD j f x := by
    have heq := value_ae (diff j f)
    rw [diff_apply] at heq
    filter_upwards [metric_acts hp hd i j (derivative univ j u),heq] with x h hx
    exact h.trans (congrArg (metricAt D i j x • ·) hx)
  have hInt (i j : Fin 2) := L2.integrable_inner (𝕜 := ℝ) (b i j) (derivative Ω i t)
  rw [← linear_flux hF hi f φ hs]
  change (∑ i, ∑ j, ⟪b i j,derivative Ω i t⟫) = _
  simp_rw [L2.inner_def]
  have hInt' (i : Fin 2) : Integrable
      (fun x => ∑ j, ⟪b i j x,derivative Ω i t x⟫) :=
    integrable_finsetSum _ (fun j _ => hInt i j)
  refine Eq.trans (Finset.sum_congr rfl (fun i _ =>
    (integral_finsetSum _ (fun j _ => hInt i j)).symm)) ?_
  rw [← integral_finsetSum _ (fun i _ => hInt' i)]
  apply integral_congr_ae
  filter_upwards [smooth_identity hF hi ha hp f φ,ae_all_iff.mpr ht,
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (he i))] with x h hx h'
  simp only [h',hx]
  exact h

end Rotating.Energy.Coordinates
#print axioms Rotating.Energy.Coordinates.smooth_energy
