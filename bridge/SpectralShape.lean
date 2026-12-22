import SpectralHeight
import SpectralMean
noncomputable section
namespace Rotating.Shape.Spectral
open Set Filter Topology Metric FPW FPW.ModeBanach FPW.CenterParameters FPW.StripPacked
open Energy Energy.Meridian Energy.PlaneTransfer
open scoped Real ComplexConjugate
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 85000
set_option synthInstance.maxSize 4096

open WarpCylinder
abbrev Place := Space × ℝ

def slope (g : Space) : Band :=
  derivativeColumn hT 5 a (WallSolution.shapeMap hL.le s g)

def pos (g : Space) : Band := mulReal hT h5 (slope 0) (unitMode T + shaped g)
def position (p : Place) : Band := wallPhase (-p.2) • pos p.1
def tangentVec (p : Place) : Band := (Complex.I * wallPhase (-p.2)) • slope p.1
def heightCol (p : Place) := component 1 (position p)
def tangentCol (p : Place) (i : Fin 2) := component i (tangentVec p)
def planar := WallSolution.potential hL h5 a

theorem slope_an (g : Space) : AnalyticAt ℝ slope g :=
  analyticAt_const.add ((((laurent hT 5 a).restrictScalars ℝ).analyticAt _).comp
    ((WallSolution.shapeMap hL.le s).analyticAt g))

theorem pos_an (g : Space) : AnalyticAt ℝ pos g :=
  ((mulReal hT h5 (slope 0)).analyticAt _).comp (analyticAt_const.add (shaped.analyticAt g))

theorem fst_an (p : Place) : AnalyticAt ℝ (@Prod.fst Space ℝ) p :=
  (ContinuousLinearMap.fst ℝ Space ℝ).analyticAt p

theorem phase_an (p : Place) : AnalyticAt ℝ (fun p : Place => wallPhase (-p.2)) p :=
  (wallPhase_analyticAt _).comp ((ContinuousLinearMap.snd ℝ Space ℝ).analyticAt p).neg

theorem height_an (p : Place) : AnalyticAt ℝ heightCol p :=
  (comp_analytic 1 _).comp ((phase_an p).smul ((pos_an _).comp (fst_an p)))

theorem tangent_an (i : Fin 2) (p : Place) : AnalyticAt ℝ (fun z => tangentCol z i) p :=
  (comp_analytic i _).comp (((analyticAt_const (v := Complex.I)).mul (phase_an p)).smul
    ((slope_an _).comp (fst_an p)))

theorem planar_an (g : Space) : AnalyticAt ℝ planar g :=
  WallSolution.potential_analyticAt hL h5 a g

variable {x : ℝ}

theorem slope_value (g : Space) (hx : x ∈ Icc 0 T) (θ : ℝ) :
    value (slope g) x θ = P₁ a (WarpCylinder.coeff L s g) (WarpCylinder.coord x θ) := by
  apply (value_sum _ hx θ).unique
  have he := P₁_fourier a (coeff_shapeData hL.le s g) hs (coord_mem hx θ)
  rw [coord_re,coord_im] at he
  exact he.congr_fun (fun j => by
    rw [slope,raw_derivativeColumn _ _ _ _ _ hx,WallSolution.shapeMap_coeff])

theorem base_value (hx : x ∈ Icc 0 T) (θ : ℝ) :
    value (slope 0) x θ = roundPoint x θ := by
  rw [slope_value _ hx]
  have he : WarpCylinder.coeff L s 0 = 0 := by
    rw [← WallSolution.shapeMap_coeff hL.le,map_zero,shapeCoeff_zero]
  simp [he,P₁,mode,jet,roundPoint]

theorem pos_value (g : Space) (hx : x ∈ Icc 0 T) (θ : ℝ) :
    value (pos g) x θ = point g x θ := by
  rw [pos,value_mul _ _ hx,base_value hx,value_add _ _ hx,value_one hx,shaped_value _ hx]
  rfl

theorem height_value (g : Space) (t : ℝ) (hx : x ∈ Icc 0 T) (θ : ℝ) :
    value (heightCol (g,t)) x θ = ((mainSurface g t).P x θ 1 : ℂ) := by
  rw [heightCol,comp_value _ _ hx,position,value_smul,pos_value _ hx,main_point]

theorem tangent_value (g : Space) (t : ℝ) (i : Fin 2) (hx : x ∈ Icc 0 T) (θ : ℝ) :
    value (tangentCol (g,t) i) x θ = (turn90 ((mainSurface g t).X x θ) i : ℂ) := by
  rw [tangentCol,comp_value _ _ hx,tangentVec,value_smul,slope_value _ hx,
    mul_assoc,E_I];rfl

theorem planar_value (g : Space) (t : ℝ) (hx : x ∈ Icc 0 T) (θ : ℝ) :
    value (planar g) x θ = (scaleSq ((mainSurface g t).X x θ) : ℂ) := by
  change value _ _ _ = (scaleSq (E (wallPhase (-t) *
    P₁ a (WarpCylinder.coeff L s g) (WarpCylinder.coord x θ))) : ℂ)
  rw [E_sq,norm_mul,show ‖wallPhase (-t)‖ = 1 from Complex.norm_exp_ofReal_mul_I _,one_mul]
  apply (value_sum _ hx θ).unique
  have he := P_potential_fourier a (coeff_shapeData hL.le s g) hs (coord_mem hx θ)
  rw [coord_re,coord_im] at he
  exact he.congr_fun (fun n => by rw [planar,WallSolution.raw_potential _ _ _ _ _ hx])

end Rotating.Shape.Spectral
#print axioms Rotating.Shape.Spectral.planar_value
#print axioms Rotating.Shape.Spectral.tangent_value
#print axioms Rotating.Shape.Spectral.height_value
#print axioms Rotating.Shape.Spectral.tangent_an
#print axioms Rotating.Shape.Spectral.height_an
