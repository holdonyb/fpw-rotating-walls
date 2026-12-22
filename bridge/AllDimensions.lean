import ArenaMatch

noncomputable section
namespace Rotating
open Shape Shape.Spectral PlanarLift Filter Topology

/-- A single device and normalization selected before quantifying over
the dimension give nested sound-soft obstacles at every positive
wavenumber and every unit incident direction. -/
theorem all_dimensions : answer := by
  obtain ⟨K,hK⟩ := cutoff
  obtain ⟨D,z,hr,⟨hg,hg'⟩,_,hz,_,finish⟩ :=
    Device.small_device (good_small.and hK) 0
  exact finish (matched D hr hz hg hg')

theorem refute_unique {n : ℕ} (hn : 3 ≤ n) {k : ℝ} (hk : 0 < k)
    {d : Point n} (hd : ‖d‖ = 1) : ¬ uniqueAt k d :=
  (all_dimensions n hn k hk d hd).refutes

end Rotating
#print axioms Rotating.all_dimensions
#print axioms Rotating.refute_unique
