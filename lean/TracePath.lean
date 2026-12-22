import TraceSlice

noncomputable section
namespace Rotating.TraceReader
open MeasureTheory Filter Set Topology FPW Circle
open scoped Real
local instance : Fact (0 < (2:ℝ)*π) := ⟨by positivity⟩
set_option maxHeartbeats 1400000

/-- A continuous periodic field gives a continuous curve of L² Fourier
coefficients, including the two boundary circles when present. -/
theorem continuous_modes {U : Function2} {S : Set ℝ}
    (hc : ContinuousOn (Function.uncurry U) (S ×ˢ univ))
    (hp : ∀ x ∈ S, Function.Periodic (U x) (2*π)) :
    ∃ r : ℝ → StripEndpoint, ContinuousOn r S ∧
      ∀ x ∈ S, ∀ j, r x j = mode U j x := by
  classical
  have ex (x : ℝ) : ∃ Z : C(Angle,ℂ), x ∈ S → ∀ t : ℝ, Z t = U x t := by
    by_cases hx : x ∈ S
    · obtain ⟨Z,hZ⟩ := trace_of_periodic (continuous_slice hc hx) (hp x hx)
      exact ⟨Z, fun _ => hZ⟩
    · exact ⟨0,fun h => (hx h).elim⟩
  choose Z hZ using ex
  let J := Icc (0:ℝ) (2*π)
  let F : C(S × J,ℂ) := ⟨fun p => U p.1.val p.2.val,
    hc.comp_continuous (f := fun p : S × J => (p.1.val,p.2.val))
      (by fun_prop) (fun p => ⟨p.1.property,trivial⟩)⟩
  have hZc : ContinuousOn Z S := by
    rw [continuousOn_iff_continuous_restrict]
    apply Metric.continuous_iff.mpr
    intro x ε hε
    obtain ⟨δ,hδ,h⟩ := Metric.continuous_iff.mp F.curry.continuous x ε hε
    refine ⟨δ,hδ,fun y hy => lt_of_le_of_lt ?_ (h y hy)⟩
    apply (ContinuousMap.dist_le dist_nonneg).mpr
    intro z
    let t := AddCircle.equivIoc (2*π) 0 z
    let u : J := ⟨t.val,t.property.1.le,by simpa using t.property.2⟩
    have hu : (u.val : Angle) = z := AddCircle.coe_equivIoc
    change dist (Z y.val z) (Z x.val z) ≤ _
    rw [← hu,hZ _ y.property,hZ _ x.property]
    exact ContinuousMap.dist_apply_le_dist (f := F.curry y) (g := F.curry x) u
  let A : C(Angle,ℂ) →L[ℝ] Angular := ContinuousMap.toLp 2 angular ℝ
  refine ⟨fun x => harmonics (A (Z x)),harmonics.continuous.comp_continuousOn
    (A.continuous.comp_continuousOn hZc),?_⟩
  intro x hx j
  change (@fourierBasis (2*π) _).repr (A (Z x)) j = _
  rw [fourierBasis_repr,mode,mean_eq_fourierCoeff (Z := Z x) (hZ _ hx)]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) angular (Z x)] with t ht
  unfold A
  rw [ht]

theorem derivative_modes {T : ℝ} {r d : ℝ → StripEndpoint}
    (hc : ContinuousOn d (Ioo 0 T))
    (hd : ∀ x ∈ Ioo 0 T, ∀ j, HasDerivAt (fun t => r t j) (d x j) x)
    (x : ℝ) (hx : x ∈ Ioo 0 T) : HasDerivAt r (d x) x := by
  have h := intervalIntegral.integral_hasDerivAt_right
    (show IntervalIntegrable d volume x x by simp [IntervalIntegrable])
    (hc.stronglyMeasurableAtFilter isOpen_Ioo _ hx) (hc.continuousAt (isOpen_Ioo.mem_nhds hx))
  apply (h.add_const (r x)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  have hsub : uIcc x y ⊆ Ioo 0 T := by
    rintro z ⟨h₁,h₂⟩
    exact ⟨(lt_min hx.1 hy.1).trans_le h₁,h₂.trans_lt (max_lt hx.2 hy.2)⟩
  have hi : IntervalIntegrable d volume x y := (hc.mono hsub).intervalIntegrable
  symm
  apply add_eq_of_eq_sub
  apply lp.ext
  funext j
  let E := lp.evalCLM ℝ (fun _ : ℤ => ℂ) 2 j
  change E (∫ t in x..y, d t) = E (r y - r x)
  rw [← E.intervalIntegral_comp_comm hi,map_sub]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => E (r t))
    (fun t ht => hd t (hsub ht) j) (E.continuous.comp_continuousOn (hc.mono hsub)).intervalIntegrable

/-- Equality of physical functions on almost every slice. -/
def Slices (T : ℝ) (f : CylinderData) (U : Function2) : Prop :=
  ∀ᵐ x : ℝ, x ∈ Ioo 0 T → ∃ F : Angle → ℂ,
    (∀ t : ℝ, F t = U x t) ∧ (fun t => f (x,t)) =ᵐ[angular] F

theorem Slices.coeffs {T : ℝ} {f : CylinderData} {U : Function2} (h : Slices T f U) :
    ∀ᵐ x : ℝ, x ∈ Ioo 0 T → ∀ j, fourierCoeff (fun t : Angle => f (x,t)) j = mode U j x := by
  filter_upwards [h] with x hx hx' j
  obtain ⟨F,hF,he⟩ := hx hx'
  rw [mode,mean_eq_fourierCoeff hF]
  apply integral_congr_ae
  filter_upwards [he] with t ht
  rw [ht]

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem field_path {L : ℝ} {U Ux : Function2}
    (hu : ContinuousOn (Function.uncurry U) (closedRegion (2*L)))
    (hux : ContinuousOn (Function.uncurry Ux) (region (2*L)))
    (hx' : ∀ x ∈ Ioo 0 (2*L), ∀ t, HasDerivAt (fun y => U y t) (Ux x t) x)
    (hper : ∀ x ∈ Icc 0 (2*L), Function.Periodic (U x) (2*π))
    (V D : H →L[ℝ] CylinderData) (v : H)
    (hv : Slices (2*L) (V v) U) (hd : Slices (2*L) (D v) Ux) :
    ∃ r, RepresentsPath (T := 2*L) (readCylinder (2*L) V D) v r ∧
      ∀ x ∈ Icc 0 (2*L), ∀ j, r x j = mode U j x := by
  have hp (x : ℝ) (hx : x ∈ Ioo 0 (2*L)) : Function.Periodic (Ux x) (2*π) := by
    intro t
    apply (hx' x hx (t+2*π)).unique
    apply (hx' x hx t).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact hper y (Ioo_subset_Icc_self hy) t
  obtain ⟨r,hr,er⟩ := continuous_modes hu hper
  obtain ⟨d,hc,ed⟩ := continuous_modes hux hp
  have hm (x : ℝ) (hx : x ∈ Ioo 0 (2*L)) (j : ℤ) :
      HasDerivAt (fun t => r t j) (d x j) x := by
    rw [ed x hx]
    apply (mode_deriv j hx (hu.mono (Set.prod_mono Ioo_subset_Icc_self (Subset.refl _)))
      hux hx').congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact er y (Ioo_subset_Icc_self hy) j
  refine ⟨r,represents V D v r d hr (derivative_modes hc hm) ?_ ?_,er⟩
  · filter_upwards [hv.coeffs] with x hx hx' j
    exact (hx hx' j).trans (er x (Ioo_subset_Icc_self hx') j).symm
  · filter_upwards [hd.coeffs] with x hx hx' j
    exact (hx hx' j).trans (ed x hx' j).symm

theorem cylinder_path {L : ℝ} {B U Ux Uxx Ut Utt : Function2}
    (c : Cylinder L B U Ux Uxx Ut Utt)
    (V D : H →L[ℝ] CylinderData) (v : H)
    (hv : Slices (2*L) (V v) U) (hd : Slices (2*L) (D v) Ux) :
    ∃ r, RepresentsPath (T := 2*L) (readCylinder (2*L) V D) v r ∧
      ∀ x ∈ Icc 0 (2*L), ∀ j, r x j = mode U j x := by
  exact field_path c.cont c.cont_x c.deriv_x c.period V D v hv hd

end Rotating.TraceReader
#print axioms Rotating.TraceReader.field_path
#print axioms Rotating.TraceReader.cylinder_path
#print axioms Rotating.TraceReader.derivative_modes
