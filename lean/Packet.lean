import LocalIntegral

noncomputable section
namespace Rotating
open MeasureTheory Filter Topology Set Metric
variable {n : ℕ} {μ : Measure (Point n)} {f g : Wave n} {S : Set (Point n)}
variable {x : Point n}

abbrev Hess (n : ℕ) := Point n →L[ℝ] Point n →L[ℝ] ℂ

def diagonalSum (n : ℕ) : Hess n →L[ℝ] ℂ :=
  ∑ i : Fin n, let b : Point n := EuclideanSpace.single i 1
               (ContinuousLinearMap.apply ℝ ℂ b).comp
                 (ContinuousLinearMap.apply ℝ (Point n →L[ℝ] ℂ) b)

theorem diagonal_apply (A : Hess n) : diagonalSum n A =
    ∑ i : Fin n, A (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
  simp [diagonalSum]

theorem diagonal_complex (a : ℂ) (A : Hess n) :
    diagonalSum n (a • A) = a * diagonalSum n A := by
  simp [diagonal_apply, Finset.mul_sum]

theorem lap_formula (hd : DifferentiableAt ℝ (fderiv ℝ g) x) :
    lap g x = diagonalSum n (fderiv ℝ (fderiv ℝ g) x) := by
  rw [lap,diagonal_apply]
  apply Finset.sum_congr rfl
  intro i _
  let b : Point n := EuclideanSpace.single i 1
  let B := ContinuousLinearMap.apply ℝ ℂ b
  have h := (B.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  exact DFunLike.congr_fun h b

theorem packet_lap (hs : IsCompact S) (hy : ∀ᵐ y ∂μ, y ∈ S) (hf : Integrable f μ)
    (hx : x ∈ Sᶜ) (hg : ContDiffOn ℝ 2 g {0}ᶜ) :
    lap (packet μ f g) x = ∫ y, f y * lap g (x-y) ∂μ := by
  have ho : IsOpen ({0}ᶜ : Set (Point n)) := isOpen_compl_singleton
  have h0 := hg.differentiableOn (by norm_num)
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ g) {0}ᶜ :=
    hg.fderiv_of_isOpen ho (by norm_num)
  have h2 := h1.continuousOn_fderiv_of_isOpen ho (by norm_num)
  have h3 := h1.differentiableOn (by norm_num)
  have eq : fderiv ℝ (packet μ f g) =ᶠ[𝓝 x] packet μ f (fderiv ℝ g) := by
    filter_upwards [hs.isClosed.isOpen_compl.mem_nhds hx] with z hz
    exact (away_deriv hs hy hf hz h0 h1.continuousOn).fderiv
  have hh := (away_deriv hs hy hf hx h3 h2).congr_of_eventuallyEq eq
  rw [lap_formula hh.differentiableAt,hh.fderiv]
  have hi := away_integrable hs hy hf hx h2
  unfold packet
  rw [← (diagonalSum n).integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards [hy] with y h
  have hp : x - y ≠ 0 := sub_ne_zero.mpr (fun he => hx (he.symm ▸ h))
  rw [diagonal_complex,lap_formula (h3.differentiableAt (compl_singleton_mem_nhds hp))]

theorem convolution_off_source (hn : 2 ≤ n) (hs : IsCompact S)
    (hy : ∀ᵐ y ∂μ, y ∈ S) (hf : Integrable f μ) :
    (∀ j : ℕ, ContDiffOn ℝ j (convolutionField μ f (green n)) Sᶜ) ∧
    (∀ x ∈ Sᶜ, lap (convolutionField μ f (green n)) x +
      convolutionField μ f (green n) x = 0) := by
  let G := fun z : Point n => green n ‖z‖
  have hg (j : ℕ) : ContDiffOn ℝ j G {0}ᶜ := by
    have heq : G = onRadius (green n) (0:Point n) := by funext z; simp [G,onRadius]
    rw [heq]
    exact fun z hz => ((profile n hn).smooth_off_pole (show z ≠ 0 from hz) j).contDiffWithinAt
  have hu : convolutionField μ f (green n) = packet μ f G := rfl
  rw [hu]
  refine ⟨fun j => away_smooth hs hy hf j (hg j),?_⟩
  intro z hz
  have hg2 : ContDiffOn ℝ 2 G {0}ᶜ := by simpa using hg 2
  rw [packet_lap hs hy hf hz hg2]
  have eq : (∫ y, f y * lap G (z-y) ∂μ) = ∫ y, -(f y * G (z-y)) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hy] with y h
    have hp : z - y ≠ 0 := sub_ne_zero.mpr (fun he => hz (he.symm ▸ h))
    have hu' := lap_off_pole (profile n hn) hp
    have heq : onRadius (green n) (0:Point n) = G := by funext u; simp [G,onRadius]
    rw [heq] at hu'
    rw [eq_neg_of_add_eq_zero_left hu',mul_neg]
  rw [eq, integral_neg]
  exact neg_add_cancel _

end Rotating
#print axioms Rotating.convolution_off_source
