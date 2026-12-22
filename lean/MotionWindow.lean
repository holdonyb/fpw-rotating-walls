import Motion
noncomputable section
namespace Rotating.Energy.Motion
open Set Filter Topology Metric MeasureTheory
open Coordinates Pull
set_option maxHeartbeats 320000
set_option synthInstance.maxHeartbeats 60000
set_option synthInstance.maxSize 4096

abbrev Window (S : ℝ) := ↥(closedBall (0:Plane) S)
variable {S : ℝ}
def clamp (h : 0 < S) : C(Plane,Window S) := by
  let f : Plane → Plane := fun x => (S / max S ‖x‖) • x
  have hf : Continuous f :=
    (continuous_const.div (continuous_const.max continuous_norm)
      (fun x : Plane => (h.trans_le (le_max_left S ‖x‖)).ne')).smul continuous_id
  have hb (x : Plane) : f x ∈ closedBall (0:Plane) S := by
    dsimp [f]
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (div_pos h (h.trans_le (le_max_left ..)))]
    exact (mul_le_mul_of_nonneg_left (le_max_right S ‖x‖)
      (div_pos h (h.trans_le (le_max_left ..))).le).trans_eq
      (div_mul_cancel₀ _ (h.trans_le (le_max_left ..)).ne')
  exact ⟨fun x => ⟨f x,hb x⟩,hf.subtype_mk hb⟩

theorem clamp_in (h : 0 < S) {x : Plane} (hx : ‖x‖ ≤ S) : (clamp h x).val = x := by
  change (S / max S ‖x‖) • x = x
  rw [max_eq_left hx,div_self h.ne',one_smul]

theorem clamp_norm (h : 0 < S) (x : Plane) : ‖(clamp h x).val‖ = min S ‖x‖ := by
  by_cases hx : ‖x‖ ≤ S
  · rw [clamp_in h hx,min_eq_right hx]
  have he := (not_le.mp hx).le
  change ‖(S / max S ‖x‖) • x‖ = _
  rw [max_eq_right he,min_eq_left he,norm_smul,Real.norm_eq_abs,
    abs_of_pos (div_pos h (h.trans_le he)),div_mul_cancel₀ _ (h.trans_le he).ne']

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

def observe (B : C(Window S,P →L[ℝ] Plane)) (i : Fin 2) : P →L[ℝ] C(Window S,ℝ) := by
  let L : P →ₗ[ℝ] C(Window S,ℝ) := {
    toFun p := ⟨fun x => B x p i,by fun_prop⟩
    map_add' := by
      intro p q
      apply ContinuousMap.ext
      intro x
      change B x (p+q) i = B x p i + B x q i
      rw [map_add];rfl
    map_smul' := by
      intro k p
      apply ContinuousMap.ext
      intro x
      change B x (k • p) i = k • (B x p i)
      rw [map_smul];rfl }
  refine L.mkContinuous ‖B‖ ?_
  intro p
  refine (ContinuousMap.norm_le (L p) (mul_nonneg (norm_nonneg B) (norm_nonneg p))).mpr ?_
  intro x
  change ‖B x p i‖ ≤ _
  exact (PiLp.norm_apply_le (B x p) i).trans
    (((B x).le_opNorm p).trans (mul_le_mul_of_nonneg_right (B.norm_coe_le_norm x)
      (norm_nonneg p)))

theorem observe_apply (B : C(Window S,P →L[ℝ] Plane)) (i : Fin 2) (p : P) (x : Window S) :
    observe B i p x = B x p i := rfl

end Rotating.Energy.Motion
#print axioms Rotating.Energy.Motion.clamp_norm
#print axioms Rotating.Energy.Motion.observe_apply
