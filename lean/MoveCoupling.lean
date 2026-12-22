import MoveChange
import MoveSource
noncomputable section
namespace Rotating.Energy.Coordinates
open Set Filter Topology Metric MeasureTheory Shell Weak Mask
open scoped RealInnerProductSpace ENNReal
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 65000
set_option synthInstance.maxSize 4096

namespace Change
variable {Ω V : Set Plane} (b : Stage) (f d : Change b.B Ω V)
def auxiliary := collar Ω b.rings.next (b.outer.adj b.rings.O) (b.m.coef b.rings.S)
def source := weakSource b.ret (inward Ω b.rings.r)

theorem carry {A A' : H Ω →L[ℝ] Dual (H Ω)} {r r' : Dual (H Ω)}
    {u : H Ω} {v : C(b.rings.I,ℂ)}
    (he : (A - auxiliary (Ω := Ω) b) u - source (Ω := Ω) b v = r)
    (hc : ∀ t : H V, (A u - r) (f.take t) =
      (A' (d.take (f.give u)) - r') (d.take t)) :
    (A' - auxiliary (Ω := Ω) b) (d.take (f.give u)) - source (Ω := Ω) b v = r' := by
  apply ContinuousLinearMap.ext
  intro t
  obtain ⟨s,rfl⟩ := d.onto t
  have h₁ := DFunLike.congr_fun he (f.take s)
  have h₂ := hc s
  have h₃ : auxiliary b u (f.take s) =
      auxiliary b (d.take (f.give u)) (d.take s) :=
    (f.copied d u).auxiliary b (f.same d s)
  have h₄ : source b v (f.take s) = source b v (d.take s) :=
    (f.same d s).first_load b v
  simp only [sub_apply] at h₁ h₂ ⊢
  rw [← h₃,← h₄]
  linarith only [h₁,h₂]

theorem output (u : H Ω) :
    comm (b.m.coef b.rings.S) (outward Ω b.rings.r) u =
      comm (b.m.coef b.rings.S) (outward Ω b.rings.r) (d.take (f.give u)) :=
  (f.copied d u).second_read b

end Change
end Rotating.Energy.Coordinates
#print axioms Rotating.Energy.Coordinates.Change.carry
#print axioms Rotating.Energy.Coordinates.Change.output
