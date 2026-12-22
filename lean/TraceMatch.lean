import TracePhysical

noncomputable section
namespace Rotating.TraceReader
open Filter Topology MeasureTheory Set FPW FPW.StripPacked FPW.ModeBanach Circle EndTrace
open scoped Real
variable {H Y : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def RepresentsPath {T : ℝ} (M : H →L[ℝ] Source × Source) (v : H)
    (r : ℝ → StripEndpoint) : Prop :=
  ContinuousOn r (Icc 0 T) ∧ ∃ f g : ℝ → StripEndpoint,
    ⇑(M v).1 =ᵐ[volume] f ∧ ⇑(M v).2 =ᵐ[volume] g ∧
    (∀ t ∈ Ioo 0 T, HasDerivAt (fun x => x • r x) (f t) t) ∧
    ∀ t ∈ Ioo 0 T, HasDerivAt r (g t) t

set_option maxHeartbeats 800000 in
/-- Identify all three entries of the critical input at one parameter.
The path data require only the actual zeroth-order field for every small
translation, and the whole radial interval only at translation zero. -/
theorem match_chart {s K : ℕ} {L : ℝ} {hL : 0 < L} {hs : 1 ≤ s}
    (w : Chart hL hs K) (M : H →L[ℝ] Source × Source)
    {x : Space × Y} {u : (Space × Y) × Point 2 → H}
    (hu : AnalyticAt ℝ u (x,0)) (frame : Space × Y → Frame)
    (C : Space × Y → StripPacked (2*L)) (hc₀ : C x = w.C)
    (p d : ℝ → Point 2) (hd : ∀ t, HasDerivAt p (d t) t)
    (v : Fin 2 → ℝ → ℂ) (hv : ∀ i t, v i t = (d t i : ℂ))
    (hc : ∀ i, Continuous (v i)) (hp : ∀ i, Function.Periodic (v i) (2*π))
    (ht : ∀ q, q < s+1 → ∀ i k, tangent q (frame x q i) k = mean k (v i))
    (W : Index → Wave 2)
    (hw : ∀ ν : Index, ν.length ≤ s+1 → ∀ᶠ h in 𝓝 (0 : Point 2),
      ∀ t, ContinuousAt (W ν) (p t + h))
    (hW : ∀ ν : Index, ν.length < s+1 → ∀ᶠ h in 𝓝 (0 : Point 2),
      ∀ t, DifferentiableAt ℝ (W ν) (p t + h) ∧
        ∀ i, partialD i (W ν) (p t + h) = W (i::ν) (p t + h))
    (hper : p (2*π) = p 0)
    (touch : ∀ t, W [] (p t) = w.U (2*L) t)
    (paths : ∀ᶠ h in 𝓝 (0 : Point 2), ∃ r : ℝ → StripEndpoint,
      RepresentsPath (T := 2*L) M (u (x,h)) r ∧
      (∀ j, r (2*L) j = mean j (fun t => W [] (p t + h))) ∧
      (h = 0 → ∀ t ∈ Icc 0 (2*L), ∀ j, r t j = Circle.mode w.U j t)) :
    let hT : 0 < 2*L := by linarith
    let T := terminal hT M
    let P := finiteModes hT (s+1) K M
    EndTrace.data (s+1) T u frame C (fun a => P (u (a,0))) x = (w.C,w.low,w.Z) := by
  intro hT T P
  have hbase (j : ℤ) : ∀ᶠ h in 𝓝 (0 : Point 2),
      T (u (x,h)) j = mean j (fun t => W [] (p t + h)) := by
    filter_upwards [paths] with h hp'
    obtain ⟨r,⟨hr,f,g,ef,eg,hf,hg⟩,he',_⟩ := hp'
    have hh := (samples hT (s+1) K M _ r f g ef eg hr hf hg).1 j
    simpa only [endpoint,pow_zero,inv_one,one_smul,T] using hh.trans (he' j)
  have hlast := ordered_trace T hu p d hd v hv hc hp ht W hw hW hper hbase
  have hZ : tower (frame x) (collar T u x) (s+1) [] = w.Z := by
    have e : endpoint (s+1) (tower (frame x) (collar T u x) (s+1) []) =
        endpoint (s+1) w.Z := by
      rw [hlast,w.terminal]
      simp only [Circle.mode,touch]
    apply lp.ext
    funext j
    have hh := congrArg (fun z : ℂ => (stripBracket j ^ (s+1)) • z) (congrFun e j)
    simpa only [endpoint,smul_inv_smul₀ (pow_pos (stripBracket_pos' j) (s+1)).ne'] using hh
  obtain ⟨r,⟨hr,f,g,ef,eg,hf,hg⟩,_,he'⟩ := paths.self_of_nhds
  have hlow : P (u (x,0)) = w.low := by
    apply raw_ext (s+1)
    intro j t ht'
    exact ((samples hT (s+1) K M _ r f g ef eg hr hf hg).2 j ht').trans
      ((show stripLower K (fun i y => r y i) j t = stripLower K (Circle.mode w.U) j t
        by simp [stripLower,he' rfl t ht']).trans (w.measured j ht').symm)
  exact Prod.ext hc₀ (Prod.ext hlow hZ)

end Rotating.TraceReader
#print axioms Rotating.TraceReader.match_chart
