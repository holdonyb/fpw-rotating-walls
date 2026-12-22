import SmallDevice

noncomputable section
namespace Rotating.Shape
open Set Filter Topology Metric FPW FPW.ModeBanach FPW.WarpCylinder FPW.CenterParameters
open FPW.IncidentWallBasis
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096

abbrev Reader := Space →L[ℝ] ℂ
variable {z y : ℂ} {k : ℕ}

theorem point_bound (hz : z ∈ strip T) (hk : k ≤ 2) (g : Space) :
    ‖jet (coeff L s g) k z‖ ≤ jetConstant * ‖g‖ := by
  have h := (jet_bound (coeff_shapeData hL.le s g) hs hk hz)
  refine h.trans ?_
  unfold budget jetConstant
  have hd : 0 ≤ ∑' n, decay n := tsum_nonneg (fun _ => by unfold decay; positivity)
  exact (mul_le_mul_of_nonneg_right (coeff_shapeSize hL.le s g) hd).trans_eq (by ring)

def readAt (hz : z ∈ strip T) (hk : k ≤ 2) : Reader := by
  have hsum (g : Space) := mode_summable (coeff_shapeData hL.le s g) hs hk hz
  let A : Space →ₗ[ℝ] ℂ :=
    { toFun := fun g => jet (coeff L s g) k z
      map_add' := by
        intro g v
        unfold jet
        rw [← (hsum g).tsum_add (hsum v)]
        simp only [mode,coeff_add,Pi.add_apply,mul_add,add_mul]
      map_smul' := by
        intro r g
        change jet (coeff L s (r • g)) k z = r • jet (coeff L s g) k z
        unfold jet
        rw [← (hsum g).tsum_const_smul r]
        apply tsum_congr
        intro n
        simp only [mode,coeff_smul,Pi.smul_apply,Complex.real_smul]
        ring }
  exact A.mkContinuous jetConstant (point_bound hz hk)

open Classical in
def J (k : ℕ) (z : ℂ) : Reader :=
  if h : z ∈ strip T ∧ k ≤ 2 then readAt h.1 h.2 else 0

theorem apply_J (hz : z ∈ strip T) (hk : k ≤ 2) (g : Space) :
    J k z g = jet (coeff L s g) k z := by
  rw [J,dif_pos (And.intro hz hk)]
  rfl

theorem period_J (hz : z ∈ strip T) (hy : y ∈ strip T)
    (hk : k ≤ 2) (he : Complex.exp z = Complex.exp y) : J k z = J k y := by
  apply ContinuousLinearMap.ext
  intro g
  simp only [apply_J hz hk,apply_J hy hk,jet,mode,Complex.exp_int_mul,he]

theorem point_lip (hz : z ∈ strip T) (hy : y ∈ strip T) (hk : k+1 ≤ 2) (g : Space) :
    ‖jet (coeff L s g) k y - jet (coeff L s g) k z‖ ≤ jetConstant * ‖g‖ * ‖y-z‖ :=
  (convex_strip T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun _ h => jet_hasDerivWithinAt (coeff_shapeData hL.le s g) hs hk h)
    (fun _ h => point_bound h hk g) hz hy

theorem J_lip (hz : z ∈ strip T) (hy : y ∈ strip T) (hk : k+1 ≤ 2) :
    ‖J k y - J k z‖ ≤ jetConstant * ‖y-z‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg jetConstant_nonneg (norm_nonneg _))
  intro g
  rw [sub_apply,apply_J hy (by omega),apply_J hz (by omega),mul_right_comm]
  exact point_lip hz hy hk g

theorem J_cont (hk : k+1 ≤ 2) : ContinuousOn (J k) (strip T) := by
  have h : LipschitzOnWith ⟨jetConstant,jetConstant_nonneg⟩ (J k) (strip T) :=
    LipschitzOnWith.of_dist_le_mul (fun y hy z hz => by
      rw [dist_eq_norm,dist_eq_norm]
      exact J_lip hz hy hk)
  exact h.continuousOn

theorem J_remainder (hz : z ∈ strip T) (hy : y ∈ strip T) :
    ‖J 0 y - J 0 z - (y-z) • J 1 z‖ ≤ jetConstant * ‖y-z‖ * ‖y-z‖ := by
  have hc := jetConstant_nonneg
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro g
  let f := fun v => jet (coeff L s g) 0 v - v * jet (coeff L s g) 1 z
  let A := strip T ∩ closedBall z ‖y-z‖
  have hd (v) (hv : v ∈ A) : HasDerivWithinAt f
      (jet (coeff L s g) 1 v - jet (coeff L s g) 1 z) A v := by
    have h₀ := (jet_hasDerivWithinAt (coeff_shapeData hL.le s g) hs
      (by decide : 0+1 ≤ 2) hv.1).mono (show A ⊆ strip T from inter_subset_left)
    simpa only [one_mul] using! h₀.sub (((hasDerivAt_id' v).mul_const
      (jet (coeff L s g) 1 z)).hasDerivWithinAt (s := A))
  have hb (v) (hv : v ∈ A) :
      ‖jet (coeff L s g) 1 v - jet (coeff L s g) 1 z‖ ≤ jetConstant * ‖g‖ * ‖y-z‖ :=
    (point_lip hz hv.1 (by decide : 1+1 ≤ 2) g).trans
      (mul_le_mul_of_nonneg_left (by simpa only [mem_closedBall,dist_eq_norm] using hv.2)
        (by positivity))
  have e := ((convex_strip T).inter (convex_closedBall z ‖y-z‖)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd hb ⟨hz,mem_closedBall_self (norm_nonneg _)⟩
      ⟨hy,by rw [mem_closedBall,dist_eq_norm]⟩
  rw [sub_apply,sub_apply,smul_apply,apply_J hz (by decide),apply_J hy (by decide),
    apply_J hz (by decide),smul_eq_mul]
  convert! e using 1
  · congr 1
    unfold f
    ring
  · ring

theorem J_deriv (hz : z ∈ strip T) : HasDerivWithinAt (J 0) (J 1 z) (strip T) z := by
  rw [hasDerivWithinAt_iff_tendsto_slope,tendsto_iff_dist_tendsto_zero]
  have ht : Tendsto (fun y => jetConstant * ‖y-z‖) (𝓝[strip T \ {z}] z) (𝓝 0) := by
    simpa using! ((continuous_const (y := jetConstant)).mul
      (continuous_id.sub (continuous_const (y := z))).norm).continuousWithinAt
      (s := strip T \ {z}) (x := z) |>.tendsto
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ ht
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hn : y-z ≠ 0 := sub_ne_zero.mpr hy.2
  rw [dist_eq_norm,slope_def_module,← inv_smul_smul₀ hn (J 1 z),← smul_sub,norm_smul,
    norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr hn),mul_comm ‖y-z‖]
  exact J_remainder hz hy.1

end Rotating.Shape
#print axioms Rotating.Shape.J_deriv
