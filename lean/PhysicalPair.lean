import TurnColumn

noncomputable section
namespace Rotating.Solid
open Set Topology Filter FPW FPW.ModeBanach Orbits
variable {n : ℕ} {R L : ℝ} {s K : ℕ} {hL : 0 < L} {hs : 1 ≤ s}

/-- Local requirements at a finite radius. No exterior solution at
infinity, wall analyticity or vanishing at the second curve is assumed. -/
def Realizes (hn : 3 ≤ n+1) (R : ℝ) (g : Space) (p : Circle.Chart hL hs K) : Prop :=
  ∃ (V W : Set (ℝ × ℝ)) (i : Fin n) (C B U : ℝ → ℝ → ℂ),
    (Walls L (s+1) g → Profiles V ∧ Profiles W) ∧ Above R W ∧ V.Nonempty ∧
    V ⊂ W ∧ closure V ⊂ closure W ∧ LocalProblem hn i (body n R V) C B U ∧
    ∀ z ∈ frontier W, z ∈ frontier V ∨
      C z.1 (R+z.2) = 1 ∧ B z.1 (R+z.2) = 1 ∧
      ∃ (t : ℝ) (a : ℂ), Complex.exp (Complex.I * (z.1:ℂ)) + U z.1 (R+z.2) =
        a * p.U L t

set_option maxHeartbeats 1200000 in
theorem collision_of_charts (r : Shell.Annuli) (hn : 3 ≤ n+1)
    (hr : 3 ≤ s+1) {c : ℝ} (hc : c ≠ 0) (x : Space)
    (small : 2 * traceBound (s+1) * ‖x‖ < 1)
    (v : Circle.Chart hL hs K) (hz : v.column.projected c = 0)
    (hd : (Circle.mean 1 (v.Ux L)).re ≠ 0)
    (q : Space × (ℝ × r.Params) → Inputs L)
    (ha : AnalyticAt ℝ q (x,0,r.base)) (he : q (x,0,r.base) = (v.C,v.low,v.Z))
    (A : Space ≃L[ℝ] Space)
    (hA : HasFDerivAt (fun y => observe hL hs K c (q (y,0,r.base)))
      A.toContinuousLinearMap x)
    (p : ℝ → Space → ℝ → Circle.Chart hL hs K)
    (turn : ∀ᶠ z : ℝ × Space in atTop ×ˢ 𝓝 x,
      ∀ᶠ t in 𝓝 (0:ℝ), let w := p z.1 z.2 t;
        q (rotate t z.2,t,r.physical hn z.1) = (w.C,w.low,w.Z) ∧
        ∀ θ, w.U L θ = (p z.1 z.2 0).U L (θ-t))
    (phys : ∀ᶠ z : ℝ × Space in atTop ×ˢ 𝓝 x, Realizes hn z.1 z.2 (p z.1 z.2 0)) :
    collision 1 (axialDirection hn) := by
  let col := fun R g t => (p R g t).column
  obtain ⟨G,hG,h⟩ := finite_walls r hn hr hc x small v.column hz hd q ha he A hA col
    (by
      filter_upwards [turn] with z h
      filter_upwards [h] with t ht
      refine ⟨ht.1,fun j hj => ?_⟩
      exact (Circle.Chart.shift (p := p z.1 z.2 0) (q := p z.1 z.2 t) ht.2 j).trans
        (by rw [show (p z.1 z.2 0).column.u j L = 0 from hj,mul_zero]))
  obtain ⟨R,hR,hp⟩ := (h.and ((tendsto_id.prodMk hG).eventually phys)).exists
  obtain ⟨V,W,i,C,B,U,profiles,above,ne,sub,strict,loc,trace⟩ := hp
  obtain ⟨hv,hw⟩ := profiles hR.2.2.2.2
  refine pair hn hv hw above ne sub strict loc ?_ hR.2.2.1
  intro z hz'
  rcases trace z hz' with h'|⟨hc',hb,t,a,e⟩
  · exact Or.inl h'
  · exact Or.inr ⟨hc',hb,t,a,e.trans (congrArg (a * ·) ((p R (G R) 0).trace t).symm)⟩

end Rotating.Solid
#print axioms Rotating.Solid.collision_of_charts
