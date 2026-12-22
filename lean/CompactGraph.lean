import EnergyApprox
noncomputable section
namespace Rotating.Energy.Approx
open MeasureTheory Filter Topology Set Metric Regular Mask
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096
variable {Ω : Set Plane} {f : Wave 2}

theorem average_partial (hc : ContDiff ℝ 1 f) (hs : HasCompactSupport f)
    (j : Fin 2) (i : ℕ) : partialD j (average i f) = average i (partialD j f) := by
  let L := ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)
  have hl : LocallyIntegrable ((bump i).normed volume) :=
    ((bump i).contDiff_normed (n := 1)).continuous.locallyIntegrable
  funext x
  have hi := (hs.fderiv ℝ).convolutionExists_right (L.precompR Plane) hl
    (hc.continuous_fderiv (by simp)) x
  rw [partialD,average,(hs.hasFDerivAt_convolution_right L hl hc x).fderiv,
    convolution_def,ContinuousLinearMap.integral_apply hi]
  rfl

def entry (f : Wave 2) : Option (Fin 2) → Wave 2
  | none => f
  | some j => partialD j f

theorem compact_graph (ho : IsOpen Ω) (hc : ContDiff ℝ 1 f) (hs : HasCompactSupport f)
    (hf : tsupport f ⊆ Ω) :
    ∃ t : H Ω, ⇑(restrictValue Ω t) =ᵐ[volume] f ∧
      ∀ j, ⇑(derivative Ω j t) =ᵐ[volume] partialD j f := by
  have hd (j : Option (Fin 2)) : Continuous (entry f j) ∧ HasCompactSupport (entry f j) := by
    cases j with
    | none => exact ⟨hc.continuous,hs⟩
    | some j =>
      exact ⟨(hc.continuous_fderiv_apply (by simp)).comp (continuous_id.prodMk continuous_const),
        hs.fderiv_apply ℝ _⟩
  have ht (j : Option (Fin 2)) : MemLp (entry f j) 2 volume :=
    (hd j).1.memLp_of_hasCompactSupport (hd j).2
  let a := fun j => (ht j).toLp (entry f j)
  have hv (j : Option (Fin 2)) : ⇑(a j) =ᵐ[volume] entry f j := (ht j).coeFn_toLp
  have hs' (i : ℕ) : HasCompactSupport (average i f) :=
    (bump i).hasCompactSupport_normed.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hs
  have hc' (i : ℕ) : ContDiff ℝ (↑(⊤:ℕ∞)) (average i f) :=
    (bump i).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (bump i).contDiff_normed hc.continuous.locallyIntegrable
  let F := fun i => (hs' i).toSchwartzMap (hc' i)
  have ha : Tendsto (fun i j => channel j (F i)) atTop (𝓝 a) := by
    apply tendsto_pi_nhds.mpr
    intro j
    apply convergence (hd j).1 (hd j).2 _ _ _ (hv j)
    intro i
    cases j with
    | none => exact value_ae (F i)
    | some j =>
      have he := value_ae (diff j (F i))
      rw [diff_apply] at he
      change ⇑(grad j (F i)) =ᵐ[volume] average i (partialD j f)
      rw [← average_partial hc hs]
      exact he
  have hmem : WithLp.toLp 2 a ∈ space Ω := by
    have hlim : Tendsto (fun i => graph (F i)) atTop (𝓝 (WithLp.toLp 2 a)) :=
      (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp ha
    apply (denseGraph Ω).isClosed_topologicalClosure.mem_of_tendsto hlim
    filter_upwards [inside ho hs hf] with i hi
    exact (denseGraph Ω).le_topologicalClosure (show graph (F i) ∈ denseGraph Ω from ⟨F i,hi,rfl⟩)
  exact ⟨⟨_,hmem⟩,hv none,fun j => hv (some j)⟩

end Rotating.Energy.Approx
#print axioms Rotating.Energy.Approx.compact_graph
