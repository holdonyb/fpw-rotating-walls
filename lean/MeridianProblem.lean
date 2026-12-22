import PhysicalSource
import LocalPair
noncomputable section
namespace Rotating.Energy.Meridian
open Set MeasureTheory Filter Topology Shell Weak Metric Mask Solid
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096
variable {n : ℕ} {R a b : ℝ} {Ω : Set Plane}

def reduced (N : ℕ) (R : ℝ) (w : Wave 2) (x : Plane) :=
  -lap w x - w x + ((((N:ℂ)-2)*(N-4)/4)/((R+x 1:ℝ):ℂ)^2) * w x

theorem regular_slice {x : Plane} {U : ℝ → ℝ → ℂ} (hr : 0 < R+x 1)
    (hu : ContDiffAt ℝ 2 (Function.uncurry U) (x 0,R+x 1)) (n : ℕ) :
    ContDiffAt ℝ 2 (slice R (conjugated n U)) x := by
  have hy : ContDiffAt ℝ 2 (fun z : Plane => R+z 1) x := by fun_prop
  have hw := hy.rpow_const_of_ne (p := (((n:ℝ)-1)/2)) hr.ne'
  have hf : ContDiffAt ℝ 2 (slice R U) x :=
    hu.comp (f := fun z : Plane => (z 0,R+z 1)) x (by fun_prop)
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp x hw).mul hf

theorem reduced_eq {x : Plane} {U : ℝ → ℝ → ℂ}
    (N : ℕ) (hu : ContDiffAt ℝ 2 (slice R U) x) :
    axisP N U (x 0) (R+x 1) = reduced N R (slice R U) x := by
  rw [reduced,lap_slice hu,axisP,slice]
  ring

theorem source_agrees (f : ContDiffBump (0:Plane)) {l : ℝ} (ho : f.rOut < l)
    {v w : Wave 2} (h : EqOn v w (closedBall 0 l)) (x : Plane) :
    cutSource (down f).wave v x = cutSource (down f).wave w x := by
  by_cases hx : ‖x‖ < l
  · have he : v =ᶠ[𝓝 x] w := by
      filter_upwards [ball_mem_nhds x (show 0 < l-‖x‖ by linarith)] with y hy
      apply h
      rw [mem_closedBall,dist_zero_right]
      linarith [mem_ball.mp hy,dist_triangle y x 0,dist_zero_right x,dist_zero_right y]
    simp only [cutSource,partialD,he.eq_of_nhds,he.fderiv_eq]
  have hz : (down f).wave =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [down_outside f (x := x) (by rw [dist_zero_right]; exact ho.trans_le (le_of_not_gt hx))]
      with y hy
    rw [wave,hy,Complex.ofReal_zero]
  rw [local_constant_source hz,local_constant_source hz]

theorem flat_lift (R : ℝ) {f : ContDiffBump (0:Plane)} {x : Point (n+1)} {t : ℝ}
    (h : (down f).a =ᶠ[𝓝 (foot R x)] fun _ => t) :
    revolve (lift R (down f)) =ᶠ[𝓝 x] fun _ => (t:ℂ) := by
  filter_upwards [((continuous_foot R).tendsto x).eventually h] with y hy
  exact congrArg Complex.ofReal hy

theorem separated (R : ℝ) (c f : ContDiffBump (0:Plane)) (hc : c.rOut < f.rIn)
    (x : Point (n+1)) :
    (revolve (lift R (down f)) =ᶠ[𝓝 x] fun _ => 1) ∨
      (revolve (lift R (down c)) =ᶠ[𝓝 x] fun _ => 0) := by
  by_cases h : dist (foot R x) 0 < f.rIn
  · exact Or.inl (by simpa using flat_lift R (down_inside f h))
  exact Or.inr (by simpa using flat_lift R (down_outside c (hc.trans_le (le_of_not_gt h))))

theorem local_problem (hn : 3 ≤ n+2) (r : Annuli) (c f : ContDiffBump (0:Plane))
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
    (v' : Wave 2) (hv' : ∀ z : r.Inner, v' z.val = A * v z)
    (D : Set (Point (n+2)))
    (rim : ∀ x ∈ frontier D, ‖foot R x‖ ≤ c.rIn ∧ plane (axialDirection hn) x + revolve U x = 0)
    (bd : ∀ x ∈ Dᶜ, ‖foot R x‖ ≤ r.d → ContinuousWithinAt (revolve U) Dᶜ x)
    (loc : ∀ x ∈ (closure D)ᶜ, ‖foot R x‖ ≤ r.d →
      ContDiffAt ℝ 2 (Function.uncurry U) (x 0,‖transverse x‖) ∧
      reduced (n+2) R (slice R (conjugated (n+1) U)) (foot R x) =
        cutSource (down c).wave v' (foot R x)) :
    LocalProblem hn (0:Fin (n+1)) D (lift R (down c)) (lift R (down f)) U := by
  obtain ⟨hZ,hret'⟩ := exact_return (by omega : 1 ≤ n) r f hi ho hr ha hac hdb u U w A hs hw he hv v hret
  let Z := actualReturn (0:Fin (n+1)) (lift R (down f)) U
  have heq : EqOn v' (slice R (conjugated (n+1) Z)) (closedBall 0 r.b) := by
    intro x hx
    rw [mem_closedBall,dist_zero_right] at hx
    have ht : x ∈ annulus r.a r.b := ⟨h0.trans_le (norm_nonneg _),hx⟩
    exact (hv' ⟨x,ht⟩).trans (hret' ⟨x,ht⟩).symm
  have hcf := hc.trans (r.gap.trans_eq hi.symm)
  have hf := ho.trans_lt hr
  obtain ⟨hB,hB'⟩ := rotated_mask (n := n+1) R f hf
  obtain ⟨hC,hC'⟩ := rotated_mask (n := n+1) R c (hcf.trans (f.rIn_lt_rOut.trans hf))
  refine ⟨hC.of_le (by norm_num),hB,hC',hB',separated R c f hcf,?_,?_,fun _ => away_axis R f hf,?_,?_⟩
  · intro x hx
    obtain ⟨h1,h2⟩ := rim x hx
    have eq (k : ContDiffBump (0:Plane)) (hk : ‖foot R x‖ ≤ k.rIn) :
        revolve (lift R (down k)) x = 1 := by
      change (k (foot R x) : ℂ) = 1
      rw [k.one_of_mem_closedBall (by rwa [mem_closedBall,dist_zero_right]),Complex.ofReal_one]
    exact ⟨eq c h1,eq f (h1.trans (c.rIn_lt_rOut.trans hcf).le),h2⟩
  · exact fun x hx h => bd x hx ((support_bound R f h).trans_eq ho)
  · intro x
    by_cases hy : foot R x ∈ annulus r.c r.d
    · have hy' := hs _ hy
      simp only [foot,left,right,add_sub_cancel] at hy'
      exact Or.inr ⟨(lift_smooth R _ 2).contDiffAt,hy'⟩
    exact Or.inl (off_ring R f (by rwa [hi,ho]))
  intro x hx ht
  obtain ⟨hU,hP⟩ := loc x hx ((support_bound R f ht).trans_eq ho)
  refine ⟨hU,(lift_smooth R _ 2).contDiffAt,?_⟩
  have h1 : 0 < R+foot R x 1 := by simpa [foot] using away_axis R f hf ht
  have h2 : ContDiffAt ℝ 2 (Function.uncurry U) (foot R x 0,R+foot R x 1) := by
    simpa [foot] using hU
  have h3 : ContDiffAt ℝ 2 (slice R (lift R (down c))) (foot R x) :=
    by rw [slice_lift]; exact (down c).wave_smooth.contDiffAt
  have eq := slice_comm (n+2) h3 (regular_slice h1 hZ.contDiffAt (n+1))
  rw [slice_lift] at eq
  rw [← reduced_eq _ (regular_slice h1 h2 (n+1)),source_agrees c hc heq,← eq] at hP
  simp only [foot,left,right,add_sub_cancel] at hP
  exact hP

end Rotating.Energy.Meridian
#print axioms Rotating.Energy.Meridian.local_problem
