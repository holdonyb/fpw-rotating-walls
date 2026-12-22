import WeakProblem
noncomputable section
namespace Rotating.Energy.Meridian
open Set MeasureTheory Filter Topology Shell Weak Metric Mask Solid
open scoped RealInnerProductSpace
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096
variable {n : ℕ} {R a b : ℝ} {Ω : Set Plane}

theorem free_smooth (hn : 2 ≤ n) {g : Wave n} (hg : Continuous g) (hk : HasCompactSupport g)
    {z : Point n} (hz : z ∉ tsupport g) :
    ContDiffAt ℝ (↑(⊤:ℕ∞)) (freeField g) z := by
  let μ := (volume : Measure (Point n)).restrict (tsupport g)
  have hi : Integrable g μ := (hg.integrable_of_hasCompactSupport hk).restrict
  have eq : freeField g = convolutionField μ g (green n) := by
    funext x
    rw [field_eq,convolutionField]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    rw [image_eq_zero_of_notMem_tsupport hy,zero_mul]
  rw [eq]
  have h := (convolution_off_source hn hk
    (ae_restrict_mem (isClosed_tsupport g).measurableSet) hi).1
  exact (contDiffOn_infty.mpr h).contDiffAt ((isClosed_tsupport g).isOpen_compl.mem_nhds hz)

theorem core_copy (f : ContDiffBump (0:Plane)) (U : ℝ → ℝ → ℂ)
    (hr : f.rOut < R) (hb : b < f.rIn) (A : ℂ)
    (hs : ∀ x ∈ annulus f.rIn f.rOut, ContDiffAt ℝ 3 (Function.uncurry U) (x 0,R+x 1)) :
    ∃ p : Smooth, ∀ y : Plane, ‖y‖ ≤ b →
      p y = A * slice R (conjugated (n+1) (actualReturn (0:Fin (n+1)) (lift R (down f)) U)) y := by
  let B := lift R (down f)
  let g := -cutSource (revolve (n := n+1) B) (revolve U)
  obtain ⟨hc,hk⟩ := rotated_mask (n := n+1) R f hr
  have haux (z : Point (n+2)) : (∃ t : ℂ, revolve B =ᶠ[𝓝 z] fun _ => t) ∨
      ContDiffAt ℝ 3 (revolve U) z := by
    by_cases hy : foot R z ∈ annulus f.rIn f.rOut
    · have ht := hs _ hy
      have hb' := (abs_le.mp (radius_bound R f (show ‖foot R z‖ ≤ f.rOut from hy.2)).1).1
      simp only [foot,left,right,add_sub_cancel] at ht
      exact Or.inr (revolve_smooth (by linarith) ht)
    exact Or.inl (off_ring R f hy)
  obtain ⟨h1,h2⟩ := regular_source hc hk haux
  have hsub : tsupport g ⊆ (foot R) ⁻¹' (annulus f.rIn f.rOut) := by
    apply closure_minimal _ ((compact_annulus _ _).isClosed.preimage (continuous_foot R))
    intro z hz
    by_contra hy
    obtain ⟨_,he⟩ := off_ring R f (z := z) hy
    exact hz ((congrArg Neg.neg (local_constant_source he (revolve U))).trans neg_zero)
  let W := slice R (conjugated (n+1) (readMeridian (0:Fin (n+1)) (freeField g)))
  have hW (x : Plane) (hx : ‖x‖ < f.rIn) : ContDiffAt ℝ (↑(⊤:ℕ∞)) W x := by
    have hp : 0 < R+x 1 := by
      have hy := (abs_le.mp (PiLp.norm_apply_le x 1)).1
      linarith [f.rIn_lt_rOut]
    let e := fun y : Plane => sectionPoint (0:Fin (n+1)) (y 0) (R+y 1)
    have hn : e x ∉ tsupport g := by
      intro ht
      have he : foot R (e x) ∈ annulus f.rIn f.rOut := hsub ht
      rw [show foot R (e x) = x from at_section R _ x hp.le] at he
      exact (not_le.mpr hx) he.1
    have hF := free_smooth (by omega : 2 ≤ n+2) h1.continuous h2 hn
    have hy : ContDiffAt ℝ (↑(⊤:ℕ∞)) (fun z : Plane => R+z 1) x := by fun_prop
    have hw := hy.rpow_const_of_ne (p := (((↑(n+1:ℕ):ℝ)-1)/2)) hp.ne'
    have he : ContDiffAt ℝ (↑(⊤:ℕ∞)) e x := by unfold e sectionPoint; fun_prop
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp x hw).mul (hF.comp x he)
  let k : ContDiffBump (0:Plane) :=
    ⟨(max b 0 + f.rIn)/2,(max b 0 + 3*f.rIn)/4,
      by have := f.rIn_pos; positivity,by linarith [max_lt hb f.rIn_pos]⟩
  let G := fun x => k x • (A * W x)
  have hG : ContDiff ℝ (↑(⊤:ℕ∞)) G := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases h : ‖x‖ < f.rIn
    · exact k.contDiff.contDiffAt.smul (contDiffAt_const.mul (hW x h))
    have ht : k.rOut < dist x 0 := by
      rw [dist_zero_right]
      change (max b 0 + 3*f.rIn)/4 < ‖x‖
      linarith [max_lt hb f.rIn_pos]
    apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [down_outside k ht] with y hy
    change (down k).a y • (A * W y) = 0
    rw [hy,zero_smul]
  have hG' : HasCompactSupport G := k.hasCompactSupport.smul_right
  refine ⟨hG'.toSchwartzMap hG,?_⟩
  intro y hy
  change k y • (A * W y) = A * W y
  rw [k.one_of_mem_closedBall,one_smul]
  rw [mem_closedBall,dist_zero_right]
  change ‖y‖ ≤ (max b 0 + f.rIn)/2
  linarith [le_max_left b (0:ℝ)]
end Rotating.Energy.Meridian
#print axioms Rotating.Energy.Meridian.core_copy
