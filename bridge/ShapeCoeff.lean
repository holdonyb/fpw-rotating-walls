import MotionMatrix
import ShapeHome

noncomputable section
namespace Rotating.Shape
open MeasureTheory Set Filter Topology Metric FPW FPW.ModeBanach FPW.CenterParameters
open Energy Energy.Coordinates
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 60000
set_option synthInstance.maxSize 4096

structure Setup (g : Space) (S : ℝ) : Prop where
  good : Good g
  large : A < S

namespace Setup
variable {g : Space} {S : ℝ} (b : Setup g S)

def frame : Motion.Frame Knob A S :=
  ⟨fromBase g,b.good.from_diff,fun _ h => from_zero g h,hA.trans b.large,b.large⟩
def reference (g : Space) : TurnControl := (center g,0)
def offset (g : Space) (z : TurnControl) := adjust z.1 - adjust (center g)
def M (z : TurnControl) := b.frame.matrix (offset g z)
def val (i : Fin 2) (z : TurnControl) := b.frame.value (offset g z) i
def Y (z : TurnControl) := Incident.embed b.frame.project (b.val 1 z)
def beta := Incident.embed b.frame.project (1 : C(Motion.Window S,ℝ))

theorem beta_ae : ∀ᵐ x, b.beta x = 1 := Incident.coord_ae b.frame.project 1

theorem offset_analytic (g : Space) (z : TurnControl) : AnalyticAt ℝ (offset g) z :=
  ((adjust_analytic z.1).comp ((ContinuousLinearMap.fst ℝ Params ℝ).analyticAt z)).sub
    analyticAt_const

theorem matrix_analytic (z : TurnControl) (i j : Fin 2) :
    AnalyticAt ℝ (fun p => b.M p i j) z :=
  (b.frame.slope i j).analyticAt _ |>.comp (offset_analytic g z)

theorem matrix_zero : b.M (reference g) = 0 := by
  rw [M,offset,reference,sub_self,b.frame.matrix_zero]

theorem val_analytic (i : Fin 2) (z : TurnControl) : AnalyticAt ℝ (b.val i) z := by
  unfold val Motion.Frame.value
  exact analyticAt_const.add (((Motion.observe b.frame.sample i).analyticAt _).comp
    (offset_analytic g z))

theorem Y_analytic (z : TurnControl) : AnalyticAt ℝ b.Y z :=
  ((Incident.embed b.frame.project).analyticAt _).comp (b.val_analytic 1 z)

theorem regular : ∀ᶠ z in 𝓝 (reference g), Regular (b.M z) (b.Y z) z.2 :=
  regular_near (M := b.M) (Y := b.Y) (b.matrix_analytic _) (b.Y_analytic _) b.matrix_zero rfl

theorem aligned {z : TurnControl} (h : Valid z.1) : Aligned (changeMap g z.1) (b.M z) :=
  b.frame.aligned (p := offset g z) (b.good.rel h)

theorem agrees {z : TurnControl} (h : Valid z.1) {x : Plane} (hx : ‖x‖ ≤ S) (i : Fin 2) :
    b.val i z (b.frame.project x) = changeMap g z.1 x i :=
  (b.frame.coord (offset g z) i hx).trans (by rw [b.good.rel h]; rfl)

theorem actual {z : TurnControl} (h : Valid z.1) {x : Plane}
    (hx : ‖changeMap g z.1 x‖ ≤ S) (i : Fin 2) :
    b.val i z (b.frame.project x) = changeMap g z.1 x i := by
  apply b.agrees h _ i
  by_contra! hi
  rw [change_fixed _ _ (b.large.trans hi).le] at hx
  exact hi.not_ge hx

theorem interior {m : Mask} (hm : ∀ x ∈ tsupport m.a, A < ‖x‖) (z : TurnControl) :
    m.interiorDeformation (b.M z) := b.frame.interior hm _

end Setup
end Rotating.Shape
#print axioms Rotating.Shape.Setup.regular
#print axioms Rotating.Shape.Setup.aligned
#print axioms Rotating.Shape.Setup.actual
