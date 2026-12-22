import MoveCoupling

noncomputable section
namespace Rotating.TraceReader.Coordinates
open MeasureTheory Energy Filter Set Topology FPW Circle Energy.Mask
open scoped Real ENNReal
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 70000
set_option synthInstance.maxSize 4096
variable {Ω : Set Plane} {L : ℝ} {b : Coordinates (2*L)} {d : ℝ × Angle → Plane}
variable {U : Function2}

theorem up_to_terminal (h : Collar b Ω d) (u : H Ω)
    (hc : ContinuousOn (Function.uncurry U) (Ioc 0 (2*L) ×ˢ univ))
    (hp : ∀ x ∈ Ioc 0 (2*L), Function.Periodic (U x) (2*π))
    (hv : Slices (2*L) (b.values Ω u) U) :
    ∀ x ∈ Ioc 0 (2*L), ∀ j, curve h u x j = mode U j x := by
  obtain ⟨r,hr,he⟩ := continuous_modes hc hp
  have he' := curve_modes h u (hc.mono (prod_mono Ioo_subset_Ioc_self Subset.rfl))
    (fun x hx => hp x (Ioo_subset_Ioc_self hx)) hv
  have eq : curve h u =ᶠ[𝓟 (Ioo 0 (2*L))] r := by
    apply eventually_principal.mpr
    intro x hx
    exact lp.ext (funext fun j => (he' x hx j).trans (he x (Ioo_subset_Ioc_self hx) j).symm)
  intro x hx j
  have hn : x ∈ closure (Ioo 0 (2*L)) := by
    rw [closure_Ioo h.pos.ne];exact Ioc_subset_Icc_self hx
  haveI : NeBot (𝓝[Ioo 0 (2*L)] x) := mem_closure_iff_nhdsWithin_neBot.mp hn
  have ht : Tendsto (curve h u) (𝓝[Ioo 0 (2*L)] x) (𝓝 (r x)) :=
    Filter.Tendsto.congr' (eq.filter_mono (le_principal_iff.mpr self_mem_nhdsWithin)).symm
      ((hr x hx).mono Ioo_subset_Ioc_self)
  have heq : curve h u x = r x :=
    tendsto_nhds_unique (curve_cont h u).continuousAt.continuousWithinAt ht
  rw [heq,he x hx]

theorem terminal_eq (h : Collar b Ω d) (u : H Ω)
    (hc : ContinuousOn (Function.uncurry U) (Ioc 0 (2*L) ×ˢ univ))
    (hp : ∀ x ∈ Ioc 0 (2*L), Function.Periodic (U x) (2*π))
    (hv : Slices (2*L) (b.values Ω u) U) (j : ℤ) :
    terminal h.pos (b.sources Ω) u j = mode U j (2*L) := by
  have he := up_to_terminal h u hc hp hv _ (right_mem_Ioc.mpr h.pos) j
  rw [curve,projIcc_of_mem _ (right_mem_Icc.mpr h.pos.le)] at he
  exact he

theorem low_eq (h : Collar b Ω d) (u : H Ω)
    (hc : ContinuousOn (Function.uncurry U) (Ioc 0 (2*L) ×ˢ univ))
    (hp : ∀ x ∈ Ioc 0 (2*L), Function.Periodic (U x) (2*π))
    (hv : Slices (2*L) (b.values Ω u) U) (hz : ∀ t, U 0 t = 0)
    (s K : ℕ) (j : ℤ) :
    EqOn (StripPacked.raw s (finiteModes h.pos s K (b.sources Ω) u) j)
      (stripLower K (mode U) j) (Icc 0 (2*L)) := by
  intro x hx
  have he : curve h u x j = mode U j x := by
    rcases hx.1.eq_or_lt with hzero|hpos
    · subst x
      rw [curve_zero]
      simp [mode,mean,show U 0 = 0 from funext hz]
    exact up_to_terminal h u hc hp hv x ⟨hpos,hx.2⟩ j
  rw [curve,projIcc_of_mem _ hx] at he
  change StripPacked.raw s (low (2*L) s K (TraceReader.read h.pos (b.sources Ω u))) j x = _
  rw [low_raw _ _ _ _ hx,he]
  rfl

end Rotating.TraceReader.Coordinates
#print axioms Rotating.TraceReader.Coordinates.terminal_eq
#print axioms Rotating.TraceReader.Coordinates.low_eq
