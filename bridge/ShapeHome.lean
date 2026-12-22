import ShapeAct
import Motion

noncomputable section
namespace Rotating.Shape
open Set Filter Topology Metric FPW FPW.ModeBanach FPW.WarpCylinder FPW.CenterParameters
open Energy Energy.PlaneTransfer
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 65000
set_option synthInstance.maxSize 4096

def Valid (q : Params) := Motion.Moves (fun x => mapField x (adjust q))
def Good (g : Space) := ∀ᶠ q in 𝓝 (center g), Valid q

theorem good_small : ∀ᶠ g in 𝓝 (0:Space), Good g := by
  have ht : Tendsto adjust (𝓝 (center 0)) (𝓝 (0:Knob)) :=
    adjust_zero ▸ (adjust_analytic (center 0)).continuousAt.tendsto
  have he : ∀ᶠ q in 𝓝 (center 0), Valid q :=
    ht.eventually (Motion.family map_diff map_compact)
  have hc : Continuous center := by unfold center; fun_prop
  exact hc.continuousAt.eventually he.eventually_nhds

open Classical in
def home (q : Params) : Plane ≃ₜ Plane :=
  if h : Valid q then Classical.choose h else Homeomorph.refl _

variable {q : Params} {g : Space}

theorem Valid.spec (h : Valid q) :
    (∀ x, home q x = act q x) ∧ ContDiff ℝ 1 (home q) ∧ ContDiff ℝ 1 (home q).symm := by
  rw [home,dif_pos h]
  exact Classical.choose_spec h

theorem Good.valid (h : Good g) : Valid (center g) := Filter.Eventually.self_of_nhds h

theorem fixed (q : Params) {x : Plane} (hx : A ≤ ‖x‖) : home q x = x := by
  by_cases h : Valid q
  · exact (h.spec.1 x).trans (act_fixed _ hx)
  rw [home,dif_neg h];rfl

theorem fixed_inv (q : Params) {x : Plane} (hx : A ≤ ‖x‖) : (home q).symm x = x :=
  (home q).symm_apply_eq.mpr (fixed q hx).symm

def changeMap (g : Space) (q : Params) : Plane ≃ₜ Plane :=
  (home (center g)).symm.trans (home q)

def fromBase (g : Space) : Plane → Knob →L[ℝ] Plane := mapField ∘ (home (center g)).symm

theorem Good.from_diff (h : Good g) : ContDiff ℝ 1 (fromBase g) :=
  map_diff.comp h.valid.spec.2.2

theorem from_zero (g : Space) {x : Plane} (hx : A ≤ ‖x‖) : fromBase g x = 0 := by
  rw [fromBase,Function.comp_apply,fixed_inv _ hx,map_fixed hx]

theorem Good.rel (h : Good g) (k : Valid q) (x : Plane) :
    changeMap g q x = x + fromBase g x (adjust q - adjust (center g)) := by
  let y := (home (center g)).symm x
  have he : y + mapField y (adjust (center g)) = x :=
    (h.valid.spec.1 y).symm.trans ((home (center g)).apply_symm_apply x)
  change home q y = x + mapField y (adjust q - adjust (center g))
  rw [k.spec.1 y,act,map_sub]
  linear_combination (norm := abel) he

theorem Good.change_diff (h : Good g) (k : Valid q) :
    ContDiff ℝ 1 (changeMap g q) ∧ ContDiff ℝ 1 (changeMap g q).symm :=
  ⟨k.spec.2.1.comp h.valid.spec.2.2,h.valid.spec.2.1.comp k.spec.2.2⟩

theorem change_fixed (g : Space) (q : Params) {x : Plane} (hx : A ≤ ‖x‖) :
    changeMap g q x = x := by
  change home q ((home (center g)).symm x) = _
  rw [fixed_inv _ hx,fixed _ hx]

theorem change_round (g : Space) (q : Params) (x : Plane) :
    changeMap g q (home (center g) x) = home q x := by
  simp [changeMap]

end Rotating.Shape
#print axioms Rotating.Shape.good_small
#print axioms Rotating.Shape.Good.rel
#print axioms Rotating.Shape.Good.change_diff
