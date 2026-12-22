import Rotating.Spherical
import Rotating.Tail

noncomputable section
namespace Rotating
open Real Set Filter Topology

def lineCut (A : ℂ) (D T : ℝ) : ℂ :=
  ∫ t in (0:ℝ)..T, spherical A (ray D t)

theorem line_bound {A F : ℂ} {D H : ℝ} (hd : 0 < D) (hh : 0 < H)
    (hf : Tendsto (lineCut A D) atTop (𝓝 F)) :
    ‖lineCut A D H - F‖ ≤ 3 * ‖A‖ / H := by
  rw [norm_sub_rev]
  apply le_of_tendsto ((hf.sub_const (lineCut A D H)).norm)
  filter_upwards [eventually_ge_atTop H] with T ht
  have hv := sphere_cont A hd
  have h := line_tail hh ht (norm_nonneg A) hv (fun t => (sphere_norm A D t).le)
    (sphere_phase A hd)
  dsimp only [lineCut]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hv.intervalIntegrable 0 H) (hv.intervalIntegrable H T),add_sub_cancel_left]
  exact h

variable {a : ℕ → ℝ} {g : ℕ → ℝ → ℂ}

/-- Uniform separated kernel estimate from a radial recursion, a
pointwise line-integral representation and scalar planar decay. -/
theorem separated_rate (hr : RadialData a g) {lo hi : ℝ} (hl : 0 < lo)
    {B : ℝ} (hB : 0 < B) (decay : ∀ r : ℝ, lo ≤ r → √r * ‖g 2 r‖ ≤ B)
    {A : ℂ} (h3 : g 3 = spherical A) (ha : a 3 = 2)
    (line : ∀ D ∈ Icc lo hi, Tendsto (lineCut A D) atTop (𝓝 (g 2 D / 2)))
    (n : ℕ) (hn : 3 ≤ n) :
    Rate a (sampled g) (g 2) lo hi n (fun _ => 1) := by
  apply hr.data.uniform_rate hl _ (hr.four_rate hl hB decay) n hn
  intro p hp
  obtain ⟨C,hC,he⟩ := sphere_compare hp
  refine ⟨2*(C*‖A‖ + 3*‖A‖)+1,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with H hh
  intro D hD
  have hd := hl.trans_le hD.1
  have h0 : 0 < H := by linarith
  have hx := he A D H hd hh
  have hy := line_bound hd h0 (line D hD)
  have hs : √H ≤ H := by
    nlinarith [Real.sq_sqrt h0.le]
  let X := (H:ℂ) * angular H 0 p (fun θ => spherical A (separation D H θ))
  have hh' : ‖X - g 2 D / 2‖ ≤ (C*‖A‖ + 3*‖A‖) / √H := by
    rw [add_div]
    apply (norm_sub_le_norm_sub_add_norm_sub X (lineCut A D H) _).trans
    exact add_le_add hx (hy.trans (by gcongr))
  have eq : meridianIntegral a (sampled g) 3 p D H - g 2 D = 2 * (X - g 2 D / 2) := by
    have eq' : sampled g 3 D H = fun θ => spherical A (separation D H θ) := by
      funext θ
      rw [sampled,h3]
    unfold meridianIntegral X
    rw [ha,eq',Complex.ofReal_ofNat,show 3-3=0 by decide]
    ring
  rw [eq,norm_mul,Complex.norm_ofNat]
  apply (mul_le_mul_of_nonneg_left hh' (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

end Rotating
