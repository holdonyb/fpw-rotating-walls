import SpectralCut
import CurveSmooth
import TurnLimit
noncomputable section
namespace Rotating.Shape
open Set Filter Topology Metric FPW FPW.ModeBanach FPW.CenterParameters
open Energy Energy.Meridian Energy.PlaneTransfer Energy.ProfileCut
open scoped Real
set_option maxHeartbeats 1950000
set_option synthInstance.maxHeartbeats 76000
set_option synthInstance.maxSize 4096

open Spectral EndTrace
structure Arena (g : Space) (n K : ℕ) where
  l : Layout
  small : Good g
  reach : Radius K g
  c : ℂ
  nz : c ≠ 0
  f : (l.site small).Family n

namespace Arena
variable {g : Space} {n K : ℕ} (e : Arena g n K)

abbrev site := e.l.site e.small
abbrev r := e.l.stage.rings.r
abbrev X := Space × e.r.Turn
abbrev SpaceH := H e.site.Ω
abbrev Chart (K : ℕ) := Circle.Chart hL h5 K
def origin : e.X := (g,0,e.r.base)
def pl (z : e.X) : Place := (z.1,z.2.1)
def ctl (z : e.X) : Spectral.Control := (e.pl z,z.2.2.1)
def atVal (z : e.X) (h : Plane) : e.site.Data := ((e.pl z,h),z.2.2)
def energy : e.X × Plane → e.SpaceH := e.f.field ∘ e.r.turnShift
def endMap : e.SpaceH →L[ℝ] StripEndpoint :=
  TraceReader.Coordinates.endRead e.site.Ω hT (e.l.col e.small none) e.c
def lowMap : e.SpaceH →L[ℝ] Band :=
  TraceReader.Coordinates.lowRead e.site.Ω hT (e.l.col e.small none) e.c 6 K
def potential (z : e.X) := corrected (exponent n) (e.ctl z)
def tangents (z : e.X) := directions (e.pl z)
def low (z : e.X) := e.lowMap (e.energy (z,0))
def inputs := EndTrace.data (L := L) 6 e.endMap e.energy e.tangents e.potential e.low

theorem energy_at (z : e.X) (h : Plane) :
    e.energy (z,h) = e.f.field (e.atVal z h) := rfl

def plL : e.X →L[ℝ] Place :=
  (ContinuousLinearMap.fst ℝ Space e.r.Turn).prod
    ((ContinuousLinearMap.fst ℝ ℝ e.r.Params).comp (ContinuousLinearMap.snd ..))

def ctlL : e.X →L[ℝ] Spectral.Control :=
  e.plL.prod ((ContinuousLinearMap.fst ℝ ℝ _).comp
    ((ContinuousLinearMap.snd ℝ ℝ e.r.Params).comp (ContinuousLinearMap.snd ..)))

theorem energy_an : AnalyticAt ℝ e.energy (e.origin,0) :=
  AnalyticAt.comp (f := e.r.turnShift) e.f.field_analytic (e.r.turnShift.analyticAt _)

theorem potential_an : AnalyticAt ℝ e.potential e.origin :=
  AnalyticAt.comp (f := e.ctlL) (corrected_an (exponent n) (g,0)) (e.ctlL.analyticAt _)

theorem tangent_an (q : ℕ) (i : Fin 2) :
    AnalyticAt ℝ (fun z => e.tangents z q i) e.origin :=
  AnalyticAt.comp (f := e.plL) (directions_an _ q i) (e.plL.analyticAt _)

theorem adm : StripPacked.Admissible hT h5 K (e.potential e.origin) :=
  (e.reach.near (exponent n)).self_of_nhds.2

theorem input_limit (hn : 3 ≤ n+2) :
    let F := observe hL h5 K d ∘ e.inputs
    AnalyticAt ℝ e.inputs e.origin ∧ AnalyticAt ℝ F e.origin ∧
    ∃ δ C : ℝ, 0 < δ ∧ ∀ᶠ R : ℝ in atTop, ∀ u ∈ ball g δ,
      dist (EndTrace.jet F (u,0,e.r.physical hn R)) (EndTrace.jet F (u,0,e.r.base))
        ≤ C / Real.sqrt R :=
  e.r.turn_limit hn hL h5 d (x := g) (K := K) (g := e.tangents)
    (u := e.f.field) e.endMap e.lowMap (v := e.potential)
    (fun q _ i => e.tangent_an q i) e.f.field_analytic e.potential_an e.adm

end Arena
end Rotating.Shape
#print axioms Rotating.Shape.Arena.input_limit
#print axioms Rotating.Shape.Arena.energy_an
