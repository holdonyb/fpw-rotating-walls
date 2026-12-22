import ArenaTrace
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

variable {e} {z : e.X} {w : Wave 2}

theorem Live.chart (h : e.Live z) (hw : e.localField z w)
    (hs : InteriorSmooth (e.site.V (e.pl z,0)) w)
    (U : Circle.Function2) (he : ∀ x ∈ Icc 0 T, ∀ θ, U x θ = e.c * w ((e.surface z).P x θ)) :
    ∃ p : Chart K, p.U = U ∧ e.inputs z = (p.C,p.low,p.Z) := by
  let p := e.surface z
  let a : Tube p e.l.stage.c.rIn e.site.Ω (e.site.V (e.pl z,0))
      (changeMap g (e.pl z,0)) e.l.stage.δ := e.l.tube e.small (u := z.1)
    (t := z.2.1) h.valid_shape none
  have st : State (exponent n) z.2.2.1 e.l.stage.c.rIn e.site.Ω (e.site.V (e.pl z,0))
      (changeMap g (e.pl z,0)) e.l.stage.δ (e.energy (z,0)) w := hw
  have ho : ∀ θ, U 0 θ = 0 := by
    intro θ
    exact (he 0 (left_mem_Icc.mpr hT.le) θ).trans
      ((congrArg (e.c * ·) (st.zero a θ)).trans (mul_zero _))
  have ht : StripPacked.endpoint 6 (e.inputs z).2.2 = fun j => Circle.mode U j T := by
    rw [h.last_modes hw hs]
    exact funext fun j => congrArg (Circle.mean j) (funext
      (he T (right_mem_Icc.mpr hT.le))).symm
  exact ⟨⟨U,e.c • p.Ux w,e.c • p.Uxx w,e.c • p.Ut w,e.c • p.Utt w,
    p.coeff (exponent n) z.2.2.1,e.potential z,e.low z,(e.inputs z).2.2,
    st.scaled a e.c he,h.valid.2,h.valid.potential,h.valid.mean,
    st.measured a e.c he 6 K,ht,ho⟩,rfl,rfl⟩

end Arena
end Rotating.Shape
#print axioms Rotating.Shape.Arena.Live.chart
