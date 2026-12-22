import EnergyReturn
import Mathlib.MeasureTheory.Measure.SeparableMeasure

noncomputable section
namespace Rotating.Energy
open MeasureTheory Set Metric Weak
open scoped RealInnerProductSpace
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 100000

set_option synthInstance.maxSize 4096
local instance : Fact ((2:ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

abbrev unitDisk := ball (0 : Plane) 1
abbrev Disk := H unitDisk

def operator (b : ℝ) : Disk →L[ℝ] Dual Disk :=
  ip Disk - (1+b^2) • mass unitDisk

theorem disk_apply (u v : Disk) (b : ℝ) :
    operator b u v = (∑ i, ⟪derivative unitDisk i u,derivative unitDisk i v⟫) -
      b^2 * ⟪restrictValue unitDisk u,restrictValue unitDisk v⟫ := by
  have he := helm_apply unitDisk u v
  change ⟪u,v⟫ - (mass unitDisk u v + mass unitDisk u v) = _ at he
  change ⟪u,v⟫ - (1+b^2) * mass unitDisk u v = _ - b^2 * mass unitDisk u v
  change _ = _ - mass unitDisk u v at he
  linarith

theorem choose_inverse {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [TopologicalSpace.SeparableSpace V] (M : V →L[ℝ] Dual V) (hs : ∀ u v, M u v = M v u)
    (hm0 : IsCompactOperator M) (R : ℝ) :
    ∃ b > max R 0, ∃ L : V ≃L[ℝ] Dual V, ∀ u, L u = (ip V - (1+b^2) • M) u := by
  obtain ⟨b,hb,he⟩ := avoid_radius M hs R
  let m := (1+b^2) • M
  have hm : IsCompactOperator m := hm0.smul (1+b^2)
  have hc : IsCoercive ((ip V - m) + m) := by
    refine ⟨1,one_pos,?_⟩
    intro u
    change 1 * ‖u‖ * ‖u‖ ≤ ⟪u,u⟫ - m u u + m u u
    rw [sub_add_cancel,one_mul,← sq,real_inner_self_eq_norm_sq]
  have hz (u : V) (e : (ip V - m) u = 0) : u = 0 := by
    apply he u
    intro v
    exact sub_eq_zero.mp (show ⟪u,v⟫ - (1+b^2) * M u v = 0 from
      DFunLike.congr_fun e v)
  have ht := compact_shift ((ip V - m)) m hm hc hz
  have hi : Function.Injective ((ip V - m)) := by
    intro x y h
    exact sub_eq_zero.mp (hz (x-y) (by rw [map_sub,h,sub_self]))
  exact ⟨b,hb,ContinuousLinearEquiv.ofBijective ((ip V - m))
    (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr ht),fun _ => rfl⟩

theorem disk_inverse (R : ℝ) : ∃ b > max R 0, ∃ L : Disk ≃L[ℝ] Dual Disk,
    ∀ u, L u = operator b u := by
  have hs (u v : Disk) : mass unitDisk u v = mass unitDisk v u :=
    real_inner_comm (restrictValue unitDisk v) (restrictValue unitDisk u)
  haveI : SecondCountableTopology Square := inferInstance
  haveI : SecondCountableTopology Bundle := inferInstance
  haveI : SecondCountableTopology Disk := inferInstance
  have hm : IsCompactOperator (mass unitDisk) :=
    (rellich unitDisk isBounded_ball).clm_comp (testValue unitDisk)
  exact choose_inverse (mass unitDisk) hs hm R

end Rotating.Energy
#print axioms Rotating.Energy.disk_inverse
