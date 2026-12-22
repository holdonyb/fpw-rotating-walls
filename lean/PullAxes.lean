import CompactGraph
import Mathlib.MeasureTheory.Function.Jacobian
noncomputable section
namespace Rotating.Energy.Coordinates
open Set MeasureTheory Filter Topology Metric Pull Meridian
open scoped RealInnerProductSpace
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096
variable {Ω V : Set Plane}

def axis (j : Fin 2) : Plane := EuclideanSpace.single j 1
def mat (F : Plane → Plane) (x : Plane) (i j : Fin 2) := fderiv ℝ F x (axis j) i

theorem jacobian (F : Plane → Plane) (x : Plane) :
    (fderiv ℝ F x).det = jac (mat F x 0 0) (mat F x 0 1) (mat F x 1 0) (mat F x 1 1) := by
  let B := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let L := (fderiv ℝ F x).toLinearMap
  have h (i j : Fin 2) : LinearMap.toMatrix B B L i j = mat F x i j := by
    simp [LinearMap.toMatrix_apply,B,L,mat,axis]
  change LinearMap.det L = _
  rw [← LinearMap.det_toMatrix B,Matrix.det_fin_two,h,h,h,h]
  rfl

theorem chain {F : Plane → Plane} {x : Plane} {g : Wave 2}
    (hf : DifferentiableAt ℝ F x) (hg : DifferentiableAt ℝ g (F x)) (j : Fin 2) :
    partialD j (g ∘ F) x = mat F x 0 j • partialD 0 g (F x) +
      mat F x 1 j • partialD 1 g (F x) := by
  change fderiv ℝ (g ∘ F) x (axis j) = _
  rw [fderiv_comp x hg hf,ContinuousLinearMap.comp_apply]
  have h : fderiv ℝ F x (axis j) = mat F x 0 j • axis 0 + mat F x 1 j • axis 1 :=
    (both _).symm
  rw [h,map_add,map_smul,map_smul]
  rfl

theorem contract {a b c d : ℝ} (h : jac a b c d ≠ 0)
    (x y s t : ℂ) :
    ⟪principal a b c d 0 0 • (a • x+c • y),a • s+c • t⟫ +
    ⟪principal a b c d 0 1 • (b • x+d • y),a • s+c • t⟫ +
    (⟪principal a b c d 1 0 • (a • x+c • y),b • s+d • t⟫ +
    ⟪principal a b c d 1 1 • (b • x+d • y),b • s+d • t⟫) =
    jac a b c d * (⟪x,s⟫ + ⟪y,t⟫) := by
  simp only [real_inner_smul_left,inner_add_left,inner_add_right,real_inner_smul_right,
    Pull.principal,row,if_true,one_ne_zero,if_false,Ring.inverse_eq_inv]
  field_simp
  unfold jac
  ring

theorem compact_test {F : Plane ≃ₜ Plane} (hf : ContDiff ℝ 1 F)
    (ho : IsOpen Ω) (hV : Bornology.IsBounded V) (hsub : F ⁻¹' V ⊆ Ω)
    {k : Mask} (hk : ∀ x, F x ∈ V → k.a x = 1)
    {K : Set Plane} (he : EqOn F id K) (hK : MeasurableSet K)
    (φ : Smooth) (hφ : tsupport ⇑φ ⊆ V) :
    ∃ t : H Ω, (∀ᵐ x, k.a x ≠ 1 → restrictValue Ω t x = 0) ∧
      (⇑(restrictValue Ω t) =ᵐ[volume.restrict K] ⇑φ) ∧
      (⇑(restrictValue Ω t) =ᵐ[volume] (⇑φ ∘ F)) ∧
      ∀ j, ⇑(derivative Ω j t) =ᵐ[volume] partialD j (⇑φ ∘ F) := by
  have hs : HasCompactSupport ⇑φ := hV.isCompact_closure.of_isClosed_subset (isClosed_tsupport _) (hφ.trans subset_closure)
  obtain ⟨t,ht,hd⟩ := Approx.compact_graph ho ((φ.smooth 1).comp hf)
    (hs.comp_homeomorph F) (by rw [tsupport_comp_eq_preimage]; exact (preimage_mono hφ).trans hsub)
  refine ⟨t,?_,?_,ht,hd⟩
  · filter_upwards [ht] with x hx hx'
    rw [hx,Function.comp_apply]
    exact image_eq_zero_of_notMem_tsupport (fun h => hx' (hk x (hφ h)))
  filter_upwards [ae_restrict_of_ae ht,ae_restrict_mem hK] with x hx hx'
  exact hx.trans (congrArg φ (he hx'))

end Rotating.Energy.Coordinates
#print axioms Rotating.Energy.Coordinates.compact_test
#print axioms Rotating.Energy.Coordinates.contract
