import Assemble

noncomputable section
namespace Rotating.Solid
open Set Topology Filter FPW FPW.ModeBanach FPW.WallProjection Orbits
variable {n : ℕ} {R L : ℝ} {V W : Set (ℝ × ℝ)}
  {s K : ℕ} {hL : 0 < L} {hs : 1 ≤ s}

/-- Data required on the bounded part of the meridian. The return is
defined by the actual volume potential in the ambient dimension. -/
structure LocalProblem (hn : 3 ≤ n+1) (i : Fin n) (D : Set (Point (n+1)))
    (C B U : ℝ → ℝ → ℂ) : Prop where
  hα : ContDiff ℝ 2 (revolve (n := n) C)
  hβ : ContDiff ℝ 4 (revolve (n := n) B)
  ha : HasCompactSupport (revolve (n := n) C)
  hb : HasCompactSupport (revolve (n := n) B)
  sep : ∀ x : Point (n+1), (revolve B =ᶠ[𝓝 x] fun _ => 1) ∨
      (revolve C =ᶠ[𝓝 x] fun _ => 0)
  rim : ∀ x ∈ frontier D, revolve C x = 1 ∧ revolve B x = 1 ∧ plane (axialDirection hn) x + revolve U x = 0
  hw : ∀ x ∈ Dᶜ, x ∈ tsupport (revolve B) → ContinuousWithinAt (revolve U) Dᶜ x
  away : ∀ x : Point (n+1), x ∈ tsupport (revolve B) → 0 < ‖transverse x‖
  h3 : ∀ x : Point (n+1), (∃ c : ℂ, revolve B =ᶠ[𝓝 x] fun _ => c) ∨
        (ContDiffAt ℝ 2 (Function.uncurry B) (x 0,‖transverse x‖) ∧
         ContDiffAt ℝ 3 (Function.uncurry U) (x 0,‖transverse x‖))
  data : ∀ x ∈ (closure D)ᶜ, x ∈ tsupport (revolve B) →
      let p := (x 0,‖transverse x‖)
      let Z := actualReturn i B U
      ContDiffAt ℝ 2 (Function.uncurry U) p ∧
      ContDiffAt ℝ 2 (Function.uncurry C) p ∧
      axisP (n+1) (conjugated n U) p.1 p.2 =
        axisP (n+1) (C * conjugated n Z) p.1 p.2 -
          C p.1 p.2 * axisP (n+1) (conjugated n Z) p.1 p.2

def OnSecond (R : ℝ) (V W : Set (ℝ × ℝ)) (C B U : ℝ → ℝ → ℂ)
    (v : Column hL hs K) : Prop :=
  ∀ p ∈ frontier W, p ∈ frontier V ∨
    C p.1 (R+p.2) = 1 ∧ B p.1 (R+p.2) = 1 ∧
    ∃ (t : ℝ) (a : ℂ), Complex.exp (Complex.I * (p.1:ℂ)) + U p.1 (R+p.2) =
      a * middleValue L (s+1) v.packed t

theorem pair (hn : 3 ≤ n+1) {i : Fin n} {C B U : ℝ → ℝ → ℂ}
    {v : Column hL hs K}
    (hv : Profiles V) (hw : Profiles W) (h : Above R W)
    (hne : V.Nonempty) (hle : V ⊂ W) (hcl : closure V ⊂ closure W)
    (localP : LocalProblem hn i (body n R V) C B U)
    (second : OnSecond R V W C B U v)
    (zero : ∀ θ, middleValue L (s+1) v.packed θ = 0) :
    collision 1 (axialDirection hn) := by
  have hm : 2 ≤ n := by omega
  have h' : Above R V := fun p hp => h p (hcl.1 hp)
  have ne := body_nonempty hm h' hne
  have sub := body_strict hm h hle
  have unit : ‖axialDirection hn‖ = 1 := by simp [axialDirection]
  have phys := (axis_field i (by omega) unit localP.hα localP.hβ localP.ha localP.hb
    localP.sep localP.rim localP.hw localP.away localP.h3 localP.data).2.2
  refine ⟨body n R V,body n R W,_,_,body_admissible hm h' hv,body_admissible hm h hw,
    ne,ne.mono sub.1,sub,closures_strict hm h hcl,phys,phys.restrict sub.1 ?_⟩
  intro x hx
  rw [body_frontier hw.isOpen h,section_iff] at hx
  rcases second _ hx with h1|⟨hc,hb,t,a,he⟩
  · apply phys.2.1
    rwa [body_frontier hv.isOpen h',section_iff]
  · have eq : R + (‖transverse x‖ - R) = ‖transverse x‖ := by ring
    simp only [eq,zero,mul_zero] at hc hb he
    have axis : inner ℝ (axialDirection hn) x = x 0 := by
      change inner ℝ (EuclideanSpace.single (0 : Fin (n+1)) (1:ℝ)) x = x 0
      simp [EuclideanSpace.inner_single_left]
    simp only [total,axis,one_mul,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,revolve,hc,hb,
      sub_add_cancel]
    exact he

end Rotating.Solid
#print axioms Rotating.Solid.pair
