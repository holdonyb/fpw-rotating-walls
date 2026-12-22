import ShapeSite

noncomputable section
namespace Rotating.Shape
open MeasureTheory Set Filter Topology Metric FPW FPW.ModeBanach FPW.CenterParameters
open Energy Energy.Coordinates Energy.Dilation Energy.Meridian Shell Weak
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 60000
set_option synthInstance.maxSize 4096

namespace Site
variable {g : Space} (a : Site g)


def Consistent (n : ℕ) (l : TurnControl → Bundle) (z : TurnControl) : Prop :=
  Incident.consistent a.device.frame.project (graph a.b.δ) (((↑(n+2:ℕ):ℝ)-2)/2)
    z.2 (a.device.M z) (a.device.val 0 z) (a.device.val 1 z) (l z)

structure Fits (n : ℕ) (l : TurnControl → Bundle) (z : TurnControl) : Prop where
  valid : Valid z.1
  consistent : a.Consistent n l z
  regular : Regular (a.device.M z) (a.device.Y z) z.2

def operator (n : ℕ) := turnEquation a.Ω (n+2) a.device.M a.device.Y a.device.beta
def rhs (n : ℕ) (l : TurnControl → Bundle) :=
  turnDatum a.Ω (n+2) a.device.M a.device.Y a.device.beta l
def aux := collar a.Ω a.b.rings.next (a.b.outer.adj a.b.rings.O) (a.b.m.coef a.b.rings.S)
def src := weakSource a.b.ret (inward a.Ω a.b.rings.r)
abbrev Inner := C(a.b.rings.r.Inner,ℂ)

def link (n : ℕ) (R : ℝ) (u : H a.Ω) (v : a.Inner) : Prop :=
  ∀ z : a.b.rings.r.Inner, v z = ∫ y, propagation (n+2) R ‖z.val-y.val‖
    (z.val 1) (y.val 1) * comm (a.b.m.coef a.b.rings.S) (outward a.Ω a.b.rings.r) u y
      ∂area (annulus a.b.rings.r.c a.b.rings.r.d)

def localState (n : ℕ) (z : TurnControl) (u : H a.Ω) (w : Wave 2) :=
  State (exponent n) z.2 a.b.c.rIn a.Ω (a.V z.1) (changeMap g z.1) a.b.δ u w

structure Physical (n : ℕ) (R : ℝ) (q : Params) (u : H a.Ω) (v : a.Inner)
    (w : Wave 2) : Prop where
  far : a.b.radius < R
  state : a.localState n (q,R⁻¹) u w
  link : a.link n R u v
  on_ring : ⇑(restrictValue a.Ω u) =ᵐ[volume.restrict (annulus a.b.lo a.b.high)]
    (w - incoming (exponent n) R⁻¹)
  smooth : ContDiffOn ℝ (↑(⊤:ℕ∞)) (w - incoming (exponent n) R⁻¹) (a.V q)
  weak : ∃ field pot : Square,
    (⇑field =ᵐ[volume.restrict (a.V q)] (w - incoming (exponent n) R⁻¹)) ∧
    (⇑pot =ᵐ[volume.restrict (a.V q)] force (n+2) R (w - incoming (exponent n) R⁻¹)) ∧
    Interior.Tested a.b.rings.r a.b.c v (a.V q) field pot

variable {n : ℕ} {l : TurnControl → Bundle} {q : Params} {R : ℝ}

theorem fit (hl : ∀ᶠ z in 𝓝 (Setup.reference g), a.Consistent n l z) :
    ∀ᶠ z in 𝓝 (Setup.reference g), a.Fits n l z := by
  have hh : ∀ᶠ z in 𝓝 (Setup.reference g), Valid z.1 :=
    (continuousAt_fst (p := Setup.reference g)).eventually a.small
  filter_upwards [hh,hl,a.device.regular] with z h1 h2 h3
  exact ⟨h1,h2,h3⟩

set_option maxHeartbeats 3500000 in
theorem physical (hn : 3 ≤ n+2) (hr : a.b.radius < R) (h : a.Fits n l (q,R⁻¹))
    (u : H a.Ω) (v : a.Inner) (hret : ∀ z : a.b.rings.r.Inner, v z = ∫ y, propagation (n+2) R ‖z.val-y.val‖
      (z.val 1) (y.val 1) * comm ((Mask.up a.b.f).coef _) (outward a.Ω a.b.rings.r) u y
        ∂area (annulus a.b.rings.r.c a.b.rings.r.d))
    (he : turnEquation a.Ω (n+2) a.device.M (fun q' => Incident.embed a.device.frame.project
        (a.device.val 1 q')) a.device.beta (q,R⁻¹) u -
      collar a.Ω a.b.rings.next (a.b.outer.adj a.b.rings.O) ((Mask.up a.b.f).coef a.b.rings.S) u -
      weakSource ((Mask.down a.b.c).adj _) (inward a.Ω a.b.rings.r) v =
        turnDatum a.Ω (n+2) a.device.M (fun q' => Incident.embed a.device.frame.project
          (a.device.val 1 q')) a.device.beta l (q,R⁻¹)) :
    ∃ w, a.Physical n R q u v w := by
  have hd := a.small.change_diff h.valid
  have hh := a.b.gap.trans a.b.middle
  obtain ⟨w,hs,_,heq,hreg,hw⟩ := state_from_energy (Ω := a.Ω) (a := a.b.lo) (b := a.b.high) hn a.b.rings a.b.c a.b.f
    rfl a.b.inner_end rfl rfl (hh.trans (a.b.high_lt.trans hr))
    a.b.lo_pos a.b.lo_lt hh u v hret (a.V q) (a.op q) (a.region q) (a.side hr q)
    a.device.M a.device.beta l (q,R⁻¹) a.b.k a.b.outer a.b.flat
    a.device.frame.project (a.device.val 0) (a.device.val 1) a.b.δ a.b.compact a.b.ann_zero
    h.consistent (changeMap g q) hd.1 hd.2 a.cfg.1 (a.bounded q) (a.inside q) (a.mask q)
    (a.inner q) (a.outer q) (a.device.aligned (z := (q,R⁻¹)) h.valid) rfl h.regular
    (a.on_cut (z := (q,R⁻¹)) h.valid)
    (fun _ hx => a.device.actual (z := (q,R⁻¹)) h.valid ((a.norm_lt hx).trans a.b.radius_lt).le 1)
    (a.device.beta_ae.mono (fun _ he _ => he)) he
  exact ⟨w,hr,hs,hret,heq,hreg,hw⟩

end Site
end Rotating.Shape
#print axioms Rotating.Shape.Site.fit
#print axioms Rotating.Shape.Site.physical
