import TurnEnergy
import TraceLow

noncomputable section
namespace Rotating.TraceReader
open Set Metric Filter Topology FPW FPW.StripPacked EndTrace Circle
open scoped Real

def line (h : Point 2) (i : Fin 2) (t : ℝ) := h + t • EuclideanSpace.single i 1

theorem line_deriv (h : Point 2) (i : Fin 2) (t : ℝ) :
    HasDerivAt (line h i) (EuclideanSpace.single i 1) t := by
  simpa only [one_smul] using! (((hasDerivAt_id' t).smul_const
    (EuclideanSpace.single i (1:ℝ))).const_add h)

/-- Differentiate a translated trace on a compact curve along one
Cartesian coordinate. The local neighborhood is uniform in angle. -/
theorem line_mean (p : ℝ → Point 2) (hp : Continuous p) {f g : Wave 2} (i : Fin 2)
    (h : Point 2) {δ : ℝ} (hδ : 0 < δ)
    (hf : ∀ y ∈ ball h δ, ∀ t, DifferentiableAt ℝ f (p t + y))
    (hg : ∀ y ∈ ball h δ, ∀ t, ContinuousAt g (p t + y))
    (he : ∀ y ∈ ball h δ, ∀ t, partialD i f (p t + y) = g (p t + y))
    (j : ℤ) :
    HasDerivAt (fun s => mean j (fun t => f (p t + line h i s)))
      (mean j (fun t => g (p t + h))) 0 := by
  let U := fun s t => f (p t + line h i (s-δ))
  let V := fun s t => g (p t + line h i (s-δ))
  have hm {y : ℝ} (hy : y ∈ Ioo 0 (2*δ)) : line h i (y-δ) ∈ ball h δ := by
    rw [mem_ball,line,dist_eq_norm,add_sub_cancel_left,norm_smul]
    simpa [abs_lt] using (show -δ < y-δ ∧ y-δ < δ from
      ⟨by linarith [hy.1],by linarith [hy.2]⟩)
  have hc : Continuous (fun z : ℝ × ℝ => p z.2 + line h i (z.1-δ)) := by
    unfold line
    fun_prop
  have hu : ContinuousOn (Function.uncurry U) (region (2*δ)) :=
    fun z hz => ((hf _ (hm hz.1) z.2).continuousAt.comp (f := fun z : ℝ × ℝ => p z.2 + line h i (z.1-δ)) hc.continuousAt).continuousWithinAt
  have hv : ContinuousOn (Function.uncurry V) (region (2*δ)) :=
    fun z hz => ((hg _ (hm hz.1) z.2).comp (f := fun z : ℝ × ℝ => p z.2 + line h i (z.1-δ)) hc.continuousAt).continuousWithinAt
  have hd (y : ℝ) (hy : y ∈ Ioo 0 (2*δ)) (t : ℝ) :
      HasDerivAt (fun s => U s t) (V y t) y := by
    have hl := (((line_deriv h i (y-δ)).scomp y
      ((hasDerivAt_id' y).sub_const δ)).const_add (p t))
    have h1 := (hf _ (hm hy) t).hasFDerivAt.comp_hasDerivAt y hl
    apply h1.congr_deriv
    simpa only [one_smul] using! he _ (hm hy) t
  have h1 := mode_deriv j (show δ ∈ Ioo 0 (2*δ) from ⟨hδ,by linarith⟩) hu hv hd
  have h1' : HasDerivAt (mode U j) (mode V j δ) (0+δ) := by rwa [zero_add]
  have h2 := h1'.scomp (0:ℝ) (show HasDerivAt (fun x : ℝ => x+δ) 1 0 from
    (hasDerivAt_id' _).add_const _)
  simpa [Function.comp_def,mode,U,V,line] using! h2

variable {X H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

theorem collar_modes {s : ℕ} {x : X} {u : X × Point 2 → H}
    (T : H →L[ℝ] StripEndpoint) (hu : AnalyticAt ℝ u (x,0))
    (F : Index → Point 2 → ℤ → ℂ)
    (base : ∀ j, ∀ᶠ h in 𝓝 (0 : Point 2), T (u (x,h)) j = F [] h j)
    (next : ∀ ν : Index, ν.length < s → ∀ i j, ∀ᶠ h in 𝓝 (0 : Point 2),
      HasDerivAt (fun t => F ν (line h i t) j) (F (i::ν) h j) 0)
    (ν : Index) (hν : ν.length ≤ s) :
    endpoint 0 (collar T u x ν) = F ν 0 := by
  have he (a : Index) (ha : a.length ≤ s) (j : ℤ) :
      ∀ᶠ h in 𝓝 (0 : Point 2), T (translated u a (x,h)) j = F a h j := by
    induction a with
    | nil => exact base j
    | cons i a ih =>
      have hs : a.length < s := by simpa using ha
      let M := (lp.evalCLM ℝ (fun _ : ℤ => ℂ) 2 j).comp T
      have hh := (translated_analytic hu a).eventually_analyticAt
      have hm : Tendsto (fun h : Point 2 => (x,h)) (𝓝 0) (𝓝 (x,0)) :=
        tendsto_const_nhds.prodMk_nhds tendsto_id
      filter_upwards [hm.eventually hh,(ih hs.le).eventually_nhds,next a hs i j] with h h1 h2 h3
      have hl := line_deriv h i 0
      have hl0 : line h i 0 = h := by simp [line]
      have h4 : HasDerivAt (fun t => (x,line h i t)) (0,EuclideanSpace.single i 1) 0 :=
        (hasDerivAt_const 0 x).prodMk hl
      have h5 : DifferentiableAt ℝ (translated u a) (x,line h i 0) :=
        hl0.symm ▸ h1.differentiableAt
      have h6 := M.hasFDerivAt.comp_hasDerivAt 0 (h5.hasFDerivAt.comp_hasDerivAt 0 h4)
      have h7 := hl.continuousAt.tendsto
      rw [hl0] at h7
      have h8 := h6.congr_of_eventuallyEq (f₁ := fun t => F a (line h i t) j)
        ((h7.eventually h2).mono fun _ eq => eq.symm)
      rw [hl0] at h8
      exact h8.unique h3
  funext j
  simpa [endpoint,collar] using (he ν hν j).self_of_nhds

/-- Only order-zero pointwise trace identification for translations is
required. The whole endpoint tower comes from the same analytic family. -/
theorem ordered_trace {s : ℕ} {x : X} {u : X × Point 2 → H}
    (T : H →L[ℝ] StripEndpoint) (hu : AnalyticAt ℝ u (x,0)) {g : Frame}
    (p d : ℝ → Point 2) (hd : ∀ t, HasDerivAt p (d t) t)
    (v : Fin 2 → ℝ → ℂ) (hv : ∀ i t, v i t = (d t i : ℂ))
    (hc : ∀ i, Continuous (v i)) (hp : ∀ i, Function.Periodic (v i) (2*π))
    (ht : ∀ q, q < s → ∀ i k, tangent q (g q i) k = mean k (v i))
    (W : Index → Wave 2)
    (hw : ∀ ν : Index, ν.length ≤ s → ∀ᶠ h in 𝓝 (0 : Point 2),
      ∀ t, ContinuousAt (W ν) (p t + h))
    (hW : ∀ ν : Index, ν.length < s → ∀ᶠ h in 𝓝 (0 : Point 2),
      ∀ t, DifferentiableAt ℝ (W ν) (p t + h) ∧
        ∀ i, partialD i (W ν) (p t + h) = W (i::ν) (p t + h))
    (hper : p (2*π) = p 0)
    (base : ∀ j, ∀ᶠ h in 𝓝 (0 : Point 2),
      T (u (x,h)) j = mean j (fun t => W [] (p t + h))) :
    endpoint s (tower g (collar T u x) s []) = fun n => mean n (fun t => W [] (p t)) := by
  have hpc : Continuous p := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have h1 (ν : Index) (hν : ν.length < s) (t : ℝ) := (hW ν hν).self_of_nhds t
  simp only [add_zero] at h1
  refine terminal_curve p d hd v hv hc hp ht W (fun ν hν t => (h1 ν hν t).1)
    (fun ν hν i t => (h1 ν hν t).2 i) ?_ hper ?_
  · intro ν hν
    apply continuous_iff_continuousAt.mpr
    intro t
    have h := (hw ν hν).self_of_nhds t
    rw [add_zero] at h
    exact h.comp (f := p) hpc.continuousAt
  · let F := fun (ν : Index) (h : Point 2) (j : ℤ) => mean j (fun t => W ν (p t + h))
    have next (ν : Index) (hν : ν.length < s) (i : Fin 2) (j : ℤ) :
        ∀ᶠ h in 𝓝 (0 : Point 2),
          HasDerivAt (fun t => F ν (line h i t) j) (F (i::ν) h j) 0 := by
      filter_upwards [((hW ν hν).and (hw (i::ν) (by simp;omega))).eventually_nhds] with h he
      obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff.mp he
      exact line_mean p hpc i h hδ (fun _ hy t => ((hb hy).1 t).1)
        (fun _ hy => (hb hy).2) (fun _ hy t => ((hb hy).1 t).2 i) j
    intro ν hν
    simpa [F] using collar_modes T hu F base next ν hν

end Rotating.TraceReader
#print axioms Rotating.TraceReader.ordered_trace
#print axioms Rotating.TraceReader.line_mean
#print axioms Rotating.TraceReader.collar_modes
