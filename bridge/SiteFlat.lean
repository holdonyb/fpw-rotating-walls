import SitePhysical

noncomputable section
namespace Rotating.Shape
open MeasureTheory Set Filter Topology Metric FPW FPW.ModeBanach FPW.CenterParameters
open Energy Energy.Coordinates Energy.Dilation Energy.Meridian Shell Weak
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 60000
set_option synthInstance.maxSize 4096

namespace Site
variable {g : Space} (a : Site g)

variable {n : ℕ} {l : TurnControl → Bundle} {q : Params}

def flatEq (n : ℕ) (l : TurnControl → Bundle) (q : Params) (u : H a.Ω) :=
  (a.operator n (q,0) - a.aux) u = a.rhs n l (q,0)

def onGap (u : H a.Ω) :=
  ⇑(restrictValue a.Ω u) =ᵐ[volume.restrict (annulus a.b.overlap a.b.high)] a.b.rings.field a.b.m u

theorem match_gap (hl : ∀ᶠ z in 𝓝 (Setup.reference g), a.Consistent n l z) :
    ∀ᶠ q in 𝓝 (center g), ∀ u, a.flatEq n l q u → a.onGap u := by
  obtain ⟨_,_,R,h,L,hL⟩ := a.cfg
  have hx := a.b.rings.match_gap (n := n+2) h a.b.gap a.b.after L hL
    a.device.frame.project (graph a.b.δ) a.device.M (a.device.val 0) (a.device.val 1)
    a.device.beta a.b.ret g (a.device.matrix_analytic _) (a.device.val_analytic 1 _)
    a.device.matrix_zero a.b.disjoint (Eventually.of_forall (fun q => a.quiet (q,0))) l hl
  filter_upwards [hx] with q hq
  intro u hu
  apply hq u 0
  right
  rw [map_zero,add_zero]
  exact hu

structure Flat (n : ℕ) (q : Params) (u : H a.Ω) (w : Wave 2) : Prop where
  state : a.localState n (q,0) u w
  gap : a.onGap u
  ring : ⇑(restrictValue a.Ω u) =ᵐ[volume.restrict (annulus a.b.overlap a.b.high)]
    (w - incoming (exponent n) 0)
  smooth : ContDiffOn ℝ (↑(⊤:ℕ∞)) (w - incoming (exponent n) 0) (a.V q)
  eq : ∀ x ∈ a.V q, lap (w - incoming (exponent n) 0) x + (w - incoming (exponent n) 0) x = 0

theorem flat (h : a.Fits n l (q,0)) (u : H a.Ω) (hg : a.onGap u)
    (he : a.flatEq n l q u) : ∃ w, a.Flat n q u w := by
  have hd := a.small.change_diff h.valid
  obtain ⟨w,hs,_,heq,hreg,hp⟩ := flat_from_energy (n := n+2) (R := a.b.S) (Ω := a.Ω)
    (a := a.b.lo) (b := a.b.high) a.b.rings a.b.c rfl a.b.inner_end u
    (a.V q) (a.op q) (a.region q) (fun x hx => a.side a.b.radius_lt q x (subset_closure hx))
    a.device.M a.device.beta l (q,0) a.b.k a.b.m a.b.outer a.b.flat
    a.device.frame.project (a.device.val 0) (a.device.val 1) a.b.δ a.b.compact a.b.ann_zero
    h.consistent (changeMap g q) hd.1 hd.2 a.cfg.1 (a.bounded q) (a.inside q) (a.mask q)
    (a.inner q) (a.outer q) (a.device.aligned (z := (q,0)) h.valid) rfl h.regular
    (a.on_cut (z := (q,0)) h.valid) he
  have he' : (((↑(n+2:ℕ):ℝ)-2)/2) = exponent n := by unfold exponent;push_cast;ring
  rw [he'] at hs heq hreg hp
  refine ⟨w,hs,hg,ae_restrict_of_ae_restrict_of_subset ?_ heq,hreg,hp⟩
  intro x hx
  exact ⟨(show a.b.lo ≤ a.b.overlap by unfold Stage.lo Stage.overlap;linarith).trans hx.1,hx.2⟩

end Site
end Rotating.Shape
#print axioms Rotating.Shape.Site.match_gap
#print axioms Rotating.Shape.Site.flat
