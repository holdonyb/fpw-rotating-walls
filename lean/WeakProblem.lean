import WeakLocal
noncomputable section
namespace Rotating.Energy.Meridian
open Set MeasureTheory Filter Topology Shell Weak Metric Mask Solid
open scoped RealInnerProductSpace
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096
variable {n : ℕ} {R a b : ℝ} {Ω : Set Plane}

def force (N : ℕ) (R : ℝ) (w : Wave 2) (x : Plane) :=
  ((((N:ℂ)-2)*(N-4)/4)/((R+x 1:ℝ):ℂ)^2) * w x

theorem force_cont {V : Set Plane} (N : ℕ) {w : Wave 2} (h : ContinuousOn w V)
    (pos : ∀ x ∈ V, 0 < R+x 1) : ContinuousOn (force N R w) V := by
  unfold force
  apply ContinuousOn.mul _ h
  clear h w
  apply ContinuousOn.div continuousOn_const (by fun_prop)
  intro x hx
  exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (pos x hx).ne')

theorem homogeneity (N : ℕ) (R : ℝ) {w W : Wave 2} {x : Plane} (A : ℂ)
    (hw : ContDiffAt ℝ 2 w x) (he : W =ᶠ[𝓝 x] fun z => A*w z) :
    reduced N R W x = A * reduced N R w x := by
  let k := fun _ : Plane => A
  have ht : W =ᶠ[𝓝 x] k*w := he
  rw [reduced,reduced,nearby_lap ht,lap_prod_at contDiffAt_const hw,
    local_constant_source (c := A) (u := k) (Filter.EventuallyEq.refl _ _) w,he.eq_of_nhds]
  ring

theorem from_weak (hn : 3 ≤ n+2) (r : Annuli) (c f : ContDiffBump (0:Plane))
    (h0 : r.a = 0) (hc : c.rOut < r.b)
    (hi : f.rIn = r.c) (ho : f.rOut = r.d) (hr : r.d < R)
    (ha : 0 < a) (hac : a < r.c) (hdb : r.d < b)
    (u : H Ω) (U : ℝ → ℝ → ℂ) (w : Wave 2) (A : ℂ)
    (hs : ∀ x ∈ annulus r.c r.d, ContDiffAt ℝ 3 (Function.uncurry U) (x 0,R+x 1))
    (hw : ∀ x ∈ annulus a b, ContDiffAt ℝ (↑(⊤:ℕ∞)) w x)
    (he : ⇑(restrictValue Ω u) =ᵐ[volume.restrict (annulus a b)] w)
    (hv : EqOn (slice R (conjugated (n+1) U)) (fun z => A * w z) (annulus a b))
    (v : C(r.Inner,ℂ))
    (hret : ∀ z : r.Inner, v z = ∫ y, propagation (n+2) R ‖z.val-y.val‖
      (z.val 1) (y.val 1) * comm ((up f).coef _) (outward Ω r) u y ∂area (annulus r.c r.d))
    (g : Smooth) (hg : ∀ z : r.Inner, v z = g z.val)
    (D : Set (Point (n+2)))
    (rim : ∀ x ∈ frontier D, ‖foot R x‖ ≤ c.rIn ∧ plane (axialDirection hn) x + revolve U x = 0)
    (bd : ∀ x ∈ Dᶜ, ‖foot R x‖ ≤ r.d → ContinuousWithinAt (revolve U) Dᶜ x)
    (V : Set Plane) (op : IsOpen V)
    (loc : ∀ x ∈ (closure D)ᶜ, ‖foot R x‖ ≤ r.d →
      foot R x ∈ V ∧ ContDiffAt ℝ 2 (Function.uncurry U) (x 0,‖transverse x‖))
    (matchU : EqOn (slice R (conjugated (n+1) U)) (fun z => A * w z) V)
    (reg : ContDiffOn ℝ (↑(⊤:ℕ∞)) w V)
    (field pot : Square)
    (valEq : ⇑field =ᵐ[volume.restrict V] w)
    (potEq : ⇑pot =ᵐ[volume.restrict V] force (n+2) R w)
    (pos : ∀ x ∈ V, 0 < R+x 1)
    (weak : ∀ φ : Smooth, ∀ hφ : tsupport φ ⊆ V,
      ⟪value (Ptest φ),field⟫ + ⟪pot,value φ⟫ =
      weakSource ((down c).adj _) (inward V r) v (ofSmooth φ hφ)) :
    LocalProblem hn (0:Fin (n+1)) D (lift R (down c)) (lift R (down f)) U := by
  refine local_problem hn r c f h0 hc hi ho hr ha hac hdb u U w A hs hw he hv v hret
    (fun z => A * g z) (fun z => congrArg (A * ·) (hg z).symm) D rim bd ?_
  intro x hx ht
  obtain ⟨hy,hU⟩ := loc x hx ht
  refine ⟨hU,?_⟩
  have away : (down c).Away (annulus r.a r.b) := by
    intro y hy'
    refine ⟨0,down_outside c ?_⟩
    rw [dist_zero_right]
    apply hc.trans
    exact lt_of_not_ge (fun h => hy' ⟨h0.trans_le (norm_nonneg y),h⟩)
  have hf := local_equation op hy (down c) (compact_annulus r.a r.b) away g v hg
    field pot w _ reg (force_cont (n+2) reg.continuousOn pos) valEq potEq weak
  have heq : slice R (conjugated (n+1) U) =ᶠ[𝓝 (foot R x)] fun z => A*w z :=
    mem_of_superset (op.mem_nhds hy) fun _ h => matchU h
  have hd : ContDiffAt ℝ 2 w (foot R x) :=
    (reg.contDiffAt (op.mem_nhds hy)).of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤))
  change reduced (n+2) R w (foot R x) = _ at hf
  rw [homogeneity _ _ A hd heq,hf]
  exact ((down c).scaled_source _ A ((g.smooth 1).differentiable (by simp) _)
    (Filter.EventuallyEq.refl _ _)).symm

end Rotating.Energy.Meridian
#print axioms Rotating.Energy.Meridian.from_weak
