import AxisMask
noncomputable section
namespace Rotating.Energy.Meridian
open Set MeasureTheory Filter Topology Shell Weak Metric Mask
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096
variable {n : ℕ} {R a b : ℝ} {Ω : Set Plane}

theorem scaled_at (r : Annuli) (f : ContDiffBump (0:Plane))
    (hr : r.d < R)
    (ha : 0 < a) (hac : a < r.c) (hdb : r.d < b)
    (u : H Ω) (U : ℝ → ℝ → ℂ) (w : Wave 2) (A : ℂ)
    (hs : ∀ x ∈ annulus r.c r.d, ContDiffAt ℝ 3 (Function.uncurry U) (x 0,R+x 1))
    (hw : ∀ x ∈ annulus a b, ContDiffAt ℝ (↑(⊤:ℕ∞)) w x)
    (he : ⇑(restrictValue Ω u) =ᵐ[volume.restrict (annulus a b)] w)
    (hv : EqOn (slice R (conjugated (n+1) U)) (fun z => A * w z) (annulus a b)) :
    ∀ᵐ z : r.Outer ∂area (annulus r.c r.d),
      profileAt (n := n) (-cutSource (revolve (lift R (down f))) (revolve U)) R z.val =
        A * comm ((up f).coef _) (outward Ω r) u z := by
  obtain ⟨k,hk,ht,hf⟩ := band_cut ha hac r.second hdb
  have hz := (up f).local_source k (compact_annulus r.c r.d)
    (compact_annulus a b).measurableSet hk ht hf u w hw he
  filter_upwards [hz] with z heq
  have h1 : a < ‖z.val‖ := hac.trans_le z.property.1
  have h2 : ‖z.val‖ < b := lt_of_le_of_lt z.property.2 hdb
  have hh : slice R (conjugated (n+1) U) =ᶠ[𝓝 z.val] fun y => A * w y := by
    filter_upwards [continuous_norm.continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds h1 h2)] with y hy
    exact hv ⟨le_of_lt hy.1,le_of_lt hy.2⟩
  have hc : ContDiffAt ℝ 2 w z.val := (hw z.val ⟨h1.le,h2.le⟩).of_le
    (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤))
  have he' : slice R (lift R (down f)) = 1-(up f).wave := by
    rw [slice_lift]
    funext x
    change (f x : ℂ) = 1 - (↑(1-f x:ℝ) : ℂ)
    push_cast
    ring
  have hc' : ContDiffAt ℝ 2 (slice R (lift R (down f))) z.val := by
    rw [slice_lift]
    exact (down f).wave_smooth.contDiffAt
  have h3 : 0 < R+z.val 1 := by linarith [show -r.d ≤ z.val 1 from r.bands.right z]
  change comm ((up f).coef _) (outward Ω r) u z = _ at heq
  rw [heq,lifted_comm h3 (lift_smooth R (down f) 2).contDiffAt
    ((hs z.val z.property).of_le (by norm_num)) hc'
    ((contDiffAt_const.mul hc).congr_of_eventuallyEq hh),he',
    complementary,scaled_source _ _ A (hc.differentiableAt (by norm_num)) hh]

theorem exact_return (hn : 1 ≤ n) (r : Annuli) (f : ContDiffBump (0:Plane))
    (hi : f.rIn = r.c) (ho : f.rOut = r.d) (hr : r.d < R)
    (ha : 0 < a) (hac : a < r.c) (hdb : r.d < b)
    (u : H Ω) (U : ℝ → ℝ → ℂ) (w : Wave 2) (A : ℂ)
    (hs : ∀ x ∈ annulus r.c r.d, ContDiffAt ℝ 3 (Function.uncurry U) (x 0,R+x 1))
    (hw : ∀ x ∈ annulus a b, ContDiffAt ℝ (↑(⊤:ℕ∞)) w x)
    (he : ⇑(restrictValue Ω u) =ᵐ[volume.restrict (annulus a b)] w)
    (hv : EqOn (slice R (conjugated (n+1) U)) (fun z => A * w z) (annulus a b))
    (v : C(r.Inner,ℂ))
    (hret : ∀ z : r.Inner, v z = ∫ y, propagation (n+2) R ‖z.val-y.val‖
      (z.val 1) (y.val 1) * comm ((up f).coef _) (outward Ω r) u y ∂area (annulus r.c r.d)) :
    ContDiff ℝ 2 (Function.uncurry (actualReturn (0:Fin (n+1)) (lift R (down f)) U)) ∧
    ∀ z : r.Inner, slice R (conjugated (n+1) (actualReturn (0:Fin (n+1)) (lift R (down f)) U)) z.val = A * v z := by
  let B := lift R (down f)
  let g := -cutSource (revolve (n := n+1) B) (revolve U)
  have hx (x : Point (n+2)) : (∃ c : ℂ, revolve B =ᶠ[𝓝 x] fun _ => c) ∨
      (0 < ‖transverse x‖ ∧ ContDiffAt ℝ 2 (Function.uncurry B) (x 0,‖transverse x‖) ∧
      ContDiffAt ℝ 3 (Function.uncurry U) (x 0,‖transverse x‖)) := by
    by_cases hy : foot R x ∈ annulus r.c r.d
    · have h1 : -r.d ≤ foot R x 1 := r.bands.right ⟨_,hy⟩
      have h2 := hs _ hy
      simp only [foot,left,right,add_sub_cancel] at h1 h2
      exact Or.inr ⟨by linarith,(lift_smooth R (down f) 2).contDiffAt,h2⟩
    exact Or.inl (off_ring R f (by rwa [hi,ho]))
  obtain ⟨hc,hk⟩ := rotated_mask (n := n+1) R f (ho.trans_lt hr)
  obtain ⟨hg,hg'⟩ := regular_source (v := revolve U) hc hk
    (fun z => (hx z).imp_right fun h => revolve_smooth h.1 h.2.2)
  have hs' (x y : Point (n+2)) (h : SameRing x y) : g x = g y :=
    congrArg Neg.neg (source_on_ring h ((hx x).imp_right fun h' =>
      ⟨h'.1,h'.2.1,h'.2.2.of_le (by norm_num)⟩))
  have hout (y : Plane) (hy : y ∉ annulus r.c r.d) (hp : 0 < R+y 1) :
      readMeridian 0 g (y 0) (R+y 1) = 0 := by
    obtain ⟨_,h⟩ := off_ring (z := sectionPoint (0:Fin (n+1)) (y 0) (R+y 1)) R f
      (by rwa [at_section R _ y hp.le,hi,ho])
    exact (congrArg Neg.neg (local_constant_source h (revolve U))).trans neg_zero
  refine ⟨read_smooth 0 (true_free_inverse (by omega) hg hg').1,?_⟩
  intro z
  have hpos : 0 < R+z.val 1 := by linarith [show -r.d ≤ z.val 1 from r.bands.left z]
  have ht := measured_return hn r hr g hg.continuous hg' hs' hout ((up f).coef _) u A
    (scaled_at r f hr ha hac hdb u U w A hs hw he hv) z
  rw [profileAt,radial_power n hpos,← hret] at ht
  exact ht
end Rotating.Energy.Meridian
#print axioms Rotating.Energy.Meridian.exact_return
