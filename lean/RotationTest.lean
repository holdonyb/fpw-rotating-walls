import Rotating.Geometry
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.InnerProductSpace.LinearMap

noncomputable section
namespace Rotating
open Metric Set Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {R : ℝ} {V : Set (ℝ × ℝ)}

def liftRay (R : ℝ) (w : E) (p : ℝ × ℝ) := (p.1,(R+p.2) • w)

theorem ray_section {w : E} (hw : ‖w‖ = 1) {p : ℝ × ℝ} (hp : 0 ≤ R+p.2) :
    meridian R (liftRay R w p) = p := by
  simp [meridian,liftRay,norm_smul,abs_of_nonneg hp,hw]

theorem fixed_ray {z : ℝ × E} (hz : 0 < ‖z.2‖) :
    ∃ w : E, ‖w‖ = 1 ∧ liftRay R w (meridian R z) = z := by
  refine ⟨‖z.2‖⁻¹ • z.2,by simp [norm_smul,hz.ne'],?_⟩
  simp [liftRay,meridian,smul_inv_smul₀ hz.ne']

theorem rotation_closure (h : ∀ p ∈ closure V, 0 < R + p.2) :
    closure (revolved E R V) = revolved E R (closure V) := by
  apply Subset.antisymm
  · exact closure_minimal (preimage_mono subset_closure) (isClosed_closure.preimage
      (meridian_continuous R))
  intro z hz
  have hn : 0 < ‖z.2‖ := by simpa [meridian] using h _ hz
  obtain ⟨w,hw,hz'⟩ := fixed_ray (R := R) hn
  have hm : MapsTo (liftRay R w) V (revolved E R V) := by
    intro p hp
    change meridian R (liftRay R w p) ∈ V
    rwa [ray_section hw (h p (subset_closure hp)).le]
  have hx := hm.closure (by unfold liftRay; fun_prop) hz
  rwa [hz'] at hx

/-- The closed half-plane includes points on the symmetry axis. -/
theorem exterior_connected (h : ∀ p ∈ closure V, 0 < R + p.2)
    (dim : 1 < Module.rank ℝ E)
    (hc : IsConnected {p : ℝ × ℝ | 0 ≤ R+p.2 ∧ p ∉ closure V}) :
    IsConnected (closure (revolved E R V))ᶜ := by
  let S := {p : ℝ × ℝ | 0 ≤ R+p.2 ∧ p ∉ closure V}
  let T := sphere (0 : E) 1
  let F : ((ℝ × ℝ) × E) → ℝ × E := fun q => liftRay R q.2 q.1
  have ht : IsConnected T := isConnected_sphere dim _ zero_le_one
  have hi : IsConnected (F '' (S ×ˢ T)) :=
    (hc.prod ht).image F (by unfold F liftRay; fun_prop)
  rw [rotation_closure h]
  have heq : F '' (S ×ˢ T) = (revolved E R (closure V))ᶜ := by
    ext z
    constructor
    · rintro ⟨⟨p,w⟩,⟨hp,hw⟩,rfl⟩
      change meridian R (liftRay R w p) ∉ closure V
      rw [ray_section (mem_sphere_zero_iff_norm.mp hw) hp.1]
      exact hp.2
    intro hz
    have hp : meridian R z ∈ S :=
      ⟨by simp [meridian],hz⟩
    by_cases h0 : z.2 = 0
    · obtain ⟨w,hw⟩ := ht.nonempty
      exact ⟨(meridian R z,w),⟨hp,hw⟩,Prod.ext rfl (by simp [F,liftRay,meridian,h0])⟩
    obtain ⟨w,hw,he⟩ := fixed_ray (R := R) (z := z) (norm_pos_iff.mpr h0)
    exact ⟨(meridian R z,w),⟨hp,mem_sphere_zero_iff_norm.mpr hw⟩,he⟩
  rwa [heq] at hi


/-- Retraction onto the physical meridian half-plane by clamping at
the axis. All obstacle closures lie strictly above the axis. -/
theorem exterior_from_plane (h : ∀ p ∈ closure V, 0 < R + p.2)
    (dim : 1 < Module.rank ℝ E) (hc : IsConnected (closure V)ᶜ) :
    IsConnected (closure (revolved E R V))ᶜ := by
  apply exterior_connected h dim
  let F := fun p : ℝ × ℝ => (p.1,max p.2 (-R))
  have hi := hc.image F (by unfold F; fun_prop)
  have he : F '' (closure V)ᶜ = {p : ℝ × ℝ | 0 ≤ R+p.2 ∧ p ∉ closure V} := by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      have hb : -R ≤ max q.2 (-R) := le_max_right _ _
      refine ⟨by dsimp [F]; linarith,?_⟩
      rcases le_total (-R) q.2 with he | he
      · simpa [F,max_eq_left he] using hq
      intro hw
      have ht := h _ hw
      simp [F,max_eq_right he] at ht
    rintro ⟨hp,hp'⟩
    exact ⟨p,hp',by simp [F,max_eq_left (show -R ≤ p.2 by linarith)]⟩
  rwa [he] at hi

theorem rotation_frontier (ho : IsOpen V) (h : ∀ p ∈ closure V, 0 < R + p.2) :
    frontier (revolved E R V) = revolved E R (frontier V) := by
  have hop : IsOpen (revolved E R V) := ho.preimage (meridian_continuous R)
  rw [hop.frontier_eq,ho.frontier_eq,rotation_closure h]
  rfl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem analytic_meridian {z : ℝ × H} (hz : 0 < ‖z.2‖) :
    AnalyticAt ℝ (meridian R) z := by
  have ha := (ContinuousLinearMap.snd ℝ ℝ H).analyticAt z
  have hq : AnalyticAt ℝ (fun x : ℝ × H => ‖x.2‖ ^ 2) z := by
    have h : AnalyticAt ℝ (fun x : ℝ × H => inner ℝ x.2 x.2) z :=
      ((innerSL ℝ (E := H)).analyticAt_bilinear _).comp₂ ha ha
    simpa only [real_inner_self_eq_norm_sq] using h
  have hl : AnalyticAt ℝ (fun x : ℝ × H => Real.log (‖x.2‖ ^ 2)) z :=
    AnalyticAt.comp (f := fun x : ℝ × H => ‖x.2‖ ^ 2)
      (analyticAt_log (sq_pos_of_pos hz)) hq
  have hnorm : AnalyticAt ℝ (fun x : ℝ × H => ‖x.2‖) z := by
    have ht : AnalyticAt ℝ (fun x : ℝ × H => Real.exp (Real.log (‖x.2‖ ^ 2) * (1/2))) z :=
      AnalyticAt.comp (f := fun x : ℝ × H => Real.log (‖x.2‖ ^ 2) * (1/2))
        analyticAt_rexp (hl.mul analyticAt_const)
    apply ht.congr
    filter_upwards [continuous_snd.norm.continuousAt.eventually (lt_mem_nhds hz)] with x hx
    rw [← Real.rpow_def_of_pos (sq_pos_of_pos hx),← Real.sqrt_eq_rpow,
      Real.sqrt_sq (norm_nonneg _)]
  exact ((ContinuousLinearMap.fst ℝ ℝ H).analyticAt z).prod (hnorm.sub analyticAt_const)

theorem rotation_regular {z : ℝ × H} (hz : 0 < ‖z.2‖) {φ : ℝ × ℝ → ℝ}
    (ha : AnalyticAt ℝ φ (meridian R z)) (hd : fderiv ℝ φ (meridian R z) ≠ 0) :
    AnalyticAt ℝ (φ ∘ meridian R) z ∧ fderiv ℝ (φ ∘ meridian R) z ≠ 0 := by
  have h := ha.comp (f := meridian R) (analytic_meridian hz)
  refine ⟨h,?_⟩
  intro bad
  obtain ⟨w,hw,he⟩ := fixed_ray (R := R) hz
  let p := meridian R z
  have hr : DifferentiableAt ℝ (liftRay R w) p := by unfold liftRay; fun_prop
  have hl : DifferentiableAt ℝ (φ ∘ meridian R) (liftRay R w p) := by
    unfold p
    rw [he]
    exact h.differentiableAt
  have hpos : 0 < R + p.2 := by simpa [p,meridian] using hz
  have heq : (φ ∘ meridian R) ∘ liftRay R w =ᶠ[𝓝 p] φ := by
    filter_upwards [(continuous_const.add continuous_snd).continuousAt.eventually
      (lt_mem_nhds hpos)] with t ht
    exact congrArg φ (ray_section hw (le_of_lt ht))
  apply hd
  change fderiv ℝ φ p = 0
  rw [← heq.fderiv_eq, fderiv_comp p hl hr,show liftRay R w p = z from he,bad]
  simp

end Rotating

#print axioms Rotating.rotation_closure
#print axioms Rotating.exterior_connected
#print axioms Rotating.rotation_frontier
#print axioms Rotating.exterior_from_plane
#print axioms Rotating.rotation_regular
