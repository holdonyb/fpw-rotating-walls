import CircleBalance
import PlanarUnique

noncomputable section
namespace Rotating.Energy.PlaneTransfer
open Filter Topology Set Metric FPW FPW.RegularFourier ProfileCut
open scoped RealInnerProductSpace
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096

def E : ℂ ≃L[ℝ] Plane := coords.toContinuousLinearEquiv
theorem norm_E (x : ℂ) : ‖E x‖ = ‖x‖ := coords.norm_map x

theorem one_axis : E 1 = EuclideanSpace.single 0 1 := by
  change coords 1 = _
  ext i
  fin_cases i <;> simp [coords]
theorem im_axis : E Complex.I = EuclideanSpace.single 1 1 := by
  change coords Complex.I = _
  ext i
  fin_cases i <;> simp [coords]

theorem pullD (f : Wave 2) (x e : ℂ) :
    fderiv ℝ (f ∘ E) x e = fderiv ℝ f (E x) (E e) := by
  rw [E.comp_right_fderiv]
  rfl

theorem pull_second (f : Wave 2) (x e : ℂ) :
    second (f ∘ E) e x = fderiv ℝ (fun y => fderiv ℝ f y (E e)) (E x) (E e) := by
  unfold second
  simp_rw [pullD]
  exact pullD (fun y => fderiv ℝ f y (E e)) x e

theorem pull_eqn {f : Wave 2} {S : Set Plane} (hc : ContDiffOn ℝ 2 f S)
    (he : ∀ x ∈ S, lap f x + f x = 0) : Helmholtz 1 (f ∘ E) (E ⁻¹' S) := by
  refine ⟨hc.comp E.contDiff.contDiffOn (fun _ h => h),?_⟩
  intro x hx
  rw [pull_second,pull_second,one_axis,im_axis,Complex.ofReal_one,one_pow,one_mul]
  have h := he (E x) hx
  rw [lap,Fin.sum_univ_two] at h
  exact h

theorem pt (r t : ℝ) : E (point r t) = r • ProfileCut.unit t := by
  rw [point,← Complex.real_smul,map_smul]
  rfl

theorem radiation {f : Wave 2} {c : ℝ} (ho : Rotating.outgoing 1 f)
    (hc : ∀ x, c < ‖x‖ → DifferentiableAt ℝ f x) : Sommerfeld 1 (f ∘ E) := by
  intro ε hε
  obtain ⟨R,hR,h⟩ := ho ε hε
  refine ⟨max R (c+1),hR.trans_le (le_max_left _ _),?_⟩
  intro r hr e he
  obtain ⟨hr1,hr2⟩ := max_le_iff.mp hr
  have hr0 := hR.trans_le hr1
  have hE := (norm_E e).trans he
  have hh := h r hr1 (E e) hE
  have hx : c < ‖r • E e‖ := by rw [norm_smul,hE,Real.norm_eq_abs,abs_of_pos hr0]; linarith
  have hd : HasDerivAt (fun t : ℝ => t • E e) (E e) r := by
    simpa using (hasDerivAt_id' r).smul_const (E e)
  have he' : deriv (fun t : ℝ => f (t • E e)) r = fderiv ℝ f (r • E e) (E e) :=
    ((hc _ hx).hasFDerivAt.comp_hasDerivAt r hd).deriv
  rw [he',weight_two] at hh
  rw [pullD,Function.comp_apply,← Complex.real_smul,map_smul]
  exact hh

theorem from_flux {f : Wave 2} {c a b : ℝ} (hc : 0 ≤ c) (ha : c < a) (hab : a < b)
    (hf : ContDiffOn ℝ 2 f {x | c < ‖x‖})
    (he : ∀ x, c < ‖x‖ → lap f x + f x = 0)
    (ho : Rotating.outgoing 1 f)
    (hz : (∫ x, (ProfileCut.mask (hc.trans_lt ha) hab).flow f x) = 0) :
    ∀ x, c < ‖x‖ → f x = 0 := by
  have hs : IsOpen {x : Plane | c < ‖x‖} := isOpen_lt continuous_const continuous_norm
  have hr := radiation (c := c) ho (fun x hx =>
    (hf.contDiffAt (hs.mem_nhds hx)).differentiableAt (by norm_num))
  have h := PlanarUnique.polar (hs.preimage E.continuous) (pull_eqn hf he) hc
    (fun z h => show c < ‖E z‖ by rwa [norm_E]) hr
  have hz' := circle_zero h ha hab f
    (fun r _ t => congrArg f (pt r t))
    (fun r _ t => by rw [radial,pullD,pt]; rfl) hz
  intro x hx
  let z := E.symm x
  have hez : E z = x := E.apply_symm_apply _
  have hnorm : ‖z‖ = ‖x‖ := (norm_E z).symm.trans (congrArg norm hez)
  have hpt : point ‖z‖ (Complex.arg z) = z := Complex.norm_mul_exp_arg_mul_I z
  have ht := hz' ‖z‖ (by rwa [hnorm]) (Complex.arg z)
  rwa [trace,hpt,Function.comp_apply,hez] at ht

end Rotating.Energy.PlaneTransfer
#print axioms Rotating.Energy.PlaneTransfer.from_flux
