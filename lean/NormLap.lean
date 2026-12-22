import CutField
import Rotating.Meridian

noncomputable section
namespace Rotating
open Filter Topology
variable {n : ℕ} {x : Point n} {f : ℝ → ℂ}

theorem norm_gradient (hx : 0 < ‖x‖) {z : ℂ} (hd : HasDerivAt f z ‖x‖) (i : Fin n) :
    partialD i (fun a : Point n => f ‖a‖) x = (x i:ℂ) * (z / ‖x‖) := by
  have hp : x ≠ 0 := norm_pos_iff.mp hx
  have h := radial_gradient (y := 0) hp (show HasDerivAt f z ‖x-0‖ by simpa using hd) i
  rw [show onRadius f (0 : Point n) = (fun a => f ‖a‖) by ext; simp [onRadius]] at h
  simpa [partialD] using h

theorem norm_second (hx : 0 < ‖x‖) (hf : ContDiffAt ℝ 2 f ‖x‖) (i : Fin n) :
    partialD i (partialD i (fun a : Point n => f ‖a‖)) x =
    deriv f ‖x‖ / ‖x‖ + ((x i ^ 2 : ℝ):ℂ) *
      (((deriv (deriv f) ‖x‖ * ‖x‖ - deriv f ‖x‖) / (‖x‖:ℂ)^2) / ‖x‖) := by
  let D := fun t : ℝ => deriv f t / (t:ℂ)
  let v := fun a : Point n => D ‖a‖
  let L : Point n →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj i)
  have he : partialD i (fun a : Point n => f ‖a‖) =ᶠ[𝓝 x] fun a => L a * v a := by
    filter_upwards [(continuous_norm.tendsto x).eventually (lt_mem_nhds hx),
      (continuous_norm.tendsto x).eventually (hf.eventually (by simp))] with y hy h
    exact norm_gradient hy (h.differentiableAt (by simp)).hasDerivAt i
  have hm : DifferentiableAt ℝ (deriv f) ‖x‖ := ((hf.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).differentiableAt (by simp)).clm_apply (differentiableAt_const (1:ℝ))
  have hd : HasDerivAt D ((deriv (deriv f) ‖x‖ * ‖x‖ - deriv f ‖x‖) / (‖x‖:ℂ)^2) ‖x‖ := by
    simpa [D] using hm.hasDerivAt.fun_div ((hasDerivAt_id' ‖x‖).ofReal_comp)
      (Complex.ofReal_ne_zero.mpr hx.ne')
  have hv : DifferentiableAt ℝ v x :=
    hd.differentiableAt.comp x (differentiableAt_id.norm ℝ (norm_pos_iff.mp hx))
  let b : Point n := EuclideanSpace.single i 1
  have hb : L b = 1 := by simp [L,b]
  have h1 : fderiv ℝ v x b = _ := norm_gradient hx hd i
  change fderiv ℝ (partialD i (fun a : Point n => f ‖a‖)) x b = _
  rw [he.fderiv_eq,(L.hasFDerivAt.fun_mul hv.hasFDerivAt).fderiv]
  simp only [add_apply,smul_apply,smul_eq_mul,hb,h1]
  simp [L,v,D]
  ring

theorem norm_lap (hx : 0 < ‖x‖) (hf : ContDiffAt ℝ 2 f ‖x‖) :
    lap (fun a : Point n => f ‖a‖) x = deriv (deriv f) ‖x‖ +
      (((n:ℂ)-1)/‖x‖) * deriv f ‖x‖ := by
  change ∑ i, partialD i (partialD i (fun a : Point n => f ‖a‖)) x = _
  simp_rw [norm_second hx hf]
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← Finset.sum_mul,← Complex.ofReal_sum,← EuclideanSpace.real_norm_sq_eq,Complex.ofReal_pow]
  have := Complex.ofReal_ne_zero.mpr hx.ne'
  field_simp
  ring


theorem slice_second {u : Wave n} (hu : ContDiffAt ℝ 2 u x) (i : Fin n) :
    partialD i (partialD i u) x =
      deriv (deriv (fun t : ℝ => u (x + t • EuclideanSpace.single i 1))) 0 := by
  let b : Point n := EuclideanSpace.single i 1
  let l := fun t : ℝ => x + t • b
  have hl (t : ℝ) : HasDerivAt l b t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const b).const_add x
  have he : l 0 = x := by simp [l]
  have ht : Tendsto l (𝓝 0) (𝓝 x) := by simpa only [he] using (hl 0).continuousAt.tendsto
  have h1 : deriv (u ∘ l) =ᶠ[𝓝 0] partialD i u ∘ l := by
    filter_upwards [ht.eventually (hu.eventually (by simp))] with t h
    exact ((h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hl t)).deriv
  have h2 : DifferentiableAt ℝ (partialD i u) (l 0) := by rw [he]; exact partial_two hu i
  change _ = deriv (deriv (u ∘ l)) 0
  rw [h1.deriv_eq,(h2.hasFDerivAt.comp_hasDerivAt 0 (hl 0)).deriv,he]
  rfl

def transverse (z : Point (n+1)) : Point n := WithLp.toLp 2 fun i => z i.succ

def revolve (U : ℝ → ℝ → ℂ) (z : Point (n+1)) : ℂ := U (z 0) ‖transverse z‖

theorem head_rule (z : Point (n+1)) (t : ℝ) :
    transverse (z + t • EuclideanSpace.single 0 1) = transverse z := by
  ext i
  simp [transverse]

theorem tail_rule (z : Point (n+1)) (i : Fin n) (t : ℝ) :
    transverse (z + t • EuclideanSpace.single i.succ 1) =
      transverse z + t • EuclideanSpace.single i 1 := by
  ext j
  simp [transverse]

end Rotating
#print axioms Rotating.norm_lap
