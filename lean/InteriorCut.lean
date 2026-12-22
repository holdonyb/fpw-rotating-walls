import InteriorGain
noncomputable section
namespace Rotating.Energy.Interior
open Set Filter Topology MeasureTheory TemperedDistribution FourierTransform Coordinates
open scoped SchwartzMap Real Laplacian LineDeriv
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096

def times (a b : Smooth) : Smooth := SchwartzMap.smulLeftCLM ℂ (⇑a) b
def localize (a : Smooth) (u : DistField) := smulLeftCLM ℂ (⇑a) u

theorem times_apply (a b : Smooth) (x : Plane) : times a b x = a x * b x := by
  simp [times,a.hasTemperateGrowth]

theorem lap_apply (a : Smooth) : ⇑(Δ a : Smooth) = lap a := by
  rw [SchwartzMap.laplacian_eq_sum (EuclideanSpace.basisFun (Fin 2) ℝ)]
  simp only [EuclideanSpace.basisFun_apply]
  change ⇑(∑ i, diff i (diff i a) : Smooth) = _
  rw [Fin.sum_univ_two]
  funext x
  simp only [_root_.add_apply,diff_apply,lap,Fin.sum_univ_two]
  rfl

theorem leibniz (a b : Smooth) :
    times a (Δ b) = Δ (times a b) - times (Δ a) b -
      (2:ℂ) • (times (diff 0 a) (diff 0 b) + times (diff 1 a) (diff 1 b)) := by
  ext x
  have he : ⇑(times a b) = ⇑a * ⇑b := funext (times_apply a b)
  simp only [_root_.sub_apply,_root_.add_apply,_root_.smul_apply,times_apply,
    smul_eq_mul,lap_apply,he,diff_apply]
  rw [lap_prod_at (a.smooth 2).contDiffAt (b.smooth 2).contDiffAt,cutSource,Fin.sum_univ_two]
  ring

theorem localize_lap (a : Smooth) (u : DistField) :
    Δ (localize a u) = localize a (Δ u) - localize (Δ a) u +
      (2:ℂ) • (∂_{axis 0} (localize (diff 0 a) u) + ∂_{axis 1} (localize (diff 1 a) u)) := by
  ext b
  rw [laplacian_apply_apply]
  change u (times a (Δ b)) = (Δ u) (times a b) - u (times (Δ a) b) +
    2 * (u (times (diff 0 a) (-(diff 0 b))) + u (times (diff 1 a) (-(diff 1 b))))
  rw [leibniz,laplacian_apply_apply,map_sub,map_sub,map_smul,map_add]
  simp only [times,map_neg,smul_eq_mul]
  ring

theorem base (a : Smooth) (u : Square) : MemSobolev 0 2 (localize a u) := by
  have h := a.memLp ⊤ (volume : Measure Plane)
  exact memSobolev_zero_iff.mpr ⟨(h.toLp _) • u,
    (Lp.toTemperedDistribution_smul_eq (r := 2) a.hasTemperateGrowth h u).symm⟩

end Rotating.Energy.Interior
#print axioms Rotating.Energy.Interior.localize_lap
