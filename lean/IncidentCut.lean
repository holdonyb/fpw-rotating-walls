import IncidentPower
noncomputable section
namespace Rotating.Incident
open Energy MeasureTheory Filter Topology
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1000000
variable {K : Type} [TopologicalSpace K] [CompactSpace K]
    (p : C(Plane,K)) (v : Square)

theorem scale_mem (a : C(K,ℂ)) : MemLp (fun x => a (p x) * v x) 2 volume :=
  (Lp.memLp v).of_le_mul (c := ‖a‖)
    ((a.continuous.comp p.continuous).aestronglyMeasurable.mul (Lp.memLp v).1)
    (Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (a.norm_coe_le_norm _) (norm_nonneg _))

def attach (a : C(K,ℂ)) : Square := (scale_mem p v a).toLp _

theorem attach_ae (a : C(K,ℂ)) :
    ⇑(attach p v a) =ᵐ[volume] fun x => a (p x) * v x := (scale_mem p v a).coeFn_toLp

def join : C(K,ℂ) →L[ℝ] Square := by
  let f : C(K,ℂ) →ₗ[ℝ] Square := {
    toFun := attach p v
    map_add' := by
      intro a b
      apply Lp.ext
      filter_upwards [attach_ae p v (a+b),attach_ae p v a,attach_ae p v b,
        Lp.coeFn_add (attach p v a) (attach p v b)] with x h ha hb he
      rw [h,he,Pi.add_apply,ha,hb,ContinuousMap.add_apply,add_mul]
    map_smul' := by
      intro c a
      apply Lp.ext
      filter_upwards [attach_ae p v (c • a),attach_ae p v a,
        Lp.coeFn_smul c (attach p v a)] with x h ha he
      change attach p v (c • a) x = (c • attach p v a) x
      rw [h,he,Pi.smul_apply,ha,ContinuousMap.smul_apply,smul_mul_assoc] }
  apply f.mkContinuous ‖v‖
  intro a
  rw [mul_comm]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [attach_ae p v a] with x h
  change ‖attach p v a x‖ ≤ _
  rw [h,norm_mul]
  exact mul_le_mul_of_nonneg_right (a.norm_coe_le_norm _) (norm_nonneg _)

def pack : (Option (Fin 2) → Square) →L[ℝ] Bundle where
  toFun := WithLp.toLp 2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := PiLp.continuous_toLp _ _

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}

theorem pack_at {f : X → Option (Fin 2) → Square}
    (h : ∀ i, AnalyticAt ℝ (fun z => f z i) x) :
    AnalyticAt ℝ (fun z => pack (f z)) x :=
  post (U := Option (Fin 2) → Square) (W := Bundle) pack (analyticAt_pi_iff.mpr h)

end Rotating.Incident
#print axioms Rotating.Incident.join
#print axioms Rotating.Incident.pack_at
