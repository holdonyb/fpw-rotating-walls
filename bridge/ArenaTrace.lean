import ArenaLive
noncomputable section
namespace Rotating.Shape
open Set Filter Topology Metric FPW FPW.ModeBanach FPW.CenterParameters
open Energy Energy.Meridian Energy.PlaneTransfer Energy.ProfileCut
open scoped Real
set_option maxHeartbeats 1950000
set_option synthInstance.maxHeartbeats 76000
set_option synthInstance.maxSize 4096

open Spectral EndTrace
namespace Arena
variable {g : Space} {n K : ℕ} (e : Arena g n K)

def surface (z : e.X) := mainSurface z.1 z.2.1
variable {e} {z : e.X} {w : Wave 2}

theorem Live.last_read (h : e.Live z) (hw : e.localField z w) :
    ∀ᶠ v in 𝓝 (0:Plane),
      (∀ θ, (e.surface z).P T θ + v ∈ e.site.V (e.pl z,0)) ∧
      ∀ j, e.endMap (e.energy (z,v)) j =
        Circle.mean j (fun θ => e.c * w ((e.surface z).P T θ + v)) := by
  filter_upwards [h.sliding hw,h.moves] with v hv he
  have hi := e.l.col_into e.small (e.pl z,v) none
  have ht (θ : ℝ) : changeMap g (e.pl z,v) ((e.l.col e.small none).P (T,θ)) =
      (e.surface z).P T θ + v := by
    rw [Layout.col_change,Layout.ray_central,place_eq]
    exact home_end (g := z.1) (t := z.2.1) he.1.valid θ
  refine ⟨fun θ => ?_,fun j => ?_⟩
  · rw [← ht,← hv.1];exact hi T (right_mem_Ioc.mpr hT) θ
  have hd := State.terminal hv.2 (e.l.collar e.small none) hi
    (e.l.col_cut e.small none) e.c j
  exact hd.trans (congrArg (Circle.mean j) (funext fun θ =>
    congrArg (fun x => e.c * w x) (ht θ)))

theorem Live.last_modes (h : e.Live z) (hw : e.localField z w)
    (hs : InteriorSmooth (e.site.V (e.pl z,0)) w) :
    StripPacked.endpoint s (e.inputs z).2.2 =
      fun j => Circle.mean j (fun θ => e.c * w ((e.surface z).P T θ)) := by
  have hh := right_mem_Icc.mpr hT.le
  have hp : (e.surface z).P T (2*π) = (e.surface z).P T 0 :=
    ((e.surface z).period T hh).eq
  exact translated_end e.c hs (s := 6) e.endMap h.an (g := e.tangents z)
    ((e.surface z).P T) (fun θ => turn90 ((e.surface z).X T θ))
    (end_deriv _ _) (speedEnd (e.pl z)) (fun i => tangent_value _ _ i hh)
    (fun i => cont_value _ hh) (fun i => period_value _ _)
    (fun _ hq => directions_eq _ hq) hp (h.last_read hw)

end Arena
end Rotating.Shape
#print axioms Rotating.Shape.Arena.Live.last_modes
