import WallImmersion

noncomputable section
namespace Rotating.Orbits
open FPW FPW.ModeBanach FPW.WallProjection Filter Topology Set OrbitCheck
variable {L : ℝ} {s K n : ℕ} {hL : 0 < L} {hs : 1 ≤ s}

def readout (v : Column hL hs K) : Inputs L := (v.coeff,v.low,v.outer)

theorem zero_projection {c : ℝ} (hc : c ≠ 0) (v : Column hL hs K)
    (h : ∀ j, v.u j L = 0) : v.projected c = 0 := by
  apply (traceMap_kernel hL (s+1) hc v.packed).mpr
  refine ⟨0,fun j => ?_⟩
  rw [v.band.2 j (show L ∈ Icc 0 (2*L) from ⟨hL.le,by linarith⟩),h]
  simp

def Walls (L : ℝ) (s : ℕ) (g : Space) : Prop :=
  ∀ σ ∈ Icc 0 (2*L), ∀ a : ℝ, 0 < a → Regular (recoveredWall a (ev L σ s) g)

set_option maxHeartbeats 1000000 in
theorem finite_walls (r : Shell.Annuli) (hn : 3 ≤ n)
    (hr : 3 ≤ s+1) {c : ℝ} (hc : c ≠ 0) (x : Space)
    (small : 2 * traceBound (s+1) * ‖x‖ < 1)
    (v : Column hL hs K) (hz : v.projected c = 0) (hd : (v.du 1 L).re ≠ 0)
    (q : Space × (ℝ × r.Params) → Inputs L)
    (ha : AnalyticAt ℝ q (x,0,r.base)) (he : q (x,0,r.base) = readout v)
    (A : Space ≃L[ℝ] Space)
    (hA : HasFDerivAt (fun y => observe hL hs K c (q (y,0,r.base)))
      A.toContinuousLinearMap x)
    (col : ℝ → Space → ℝ → Column hL hs K)
    (realize : ∀ᶠ z : ℝ × Space in atTop ×ˢ 𝓝 x,
      ∀ᶠ t in 𝓝 (0:ℝ), q (rotate t z.2,t,r.physical hn z.1) =
        readout (col z.1 z.2 t) ∧
      ∀ j, (col z.1 z.2 0).u j L = 0 → (col z.1 z.2 t).u j L = 0) :
    ∃ G : ℝ → Space, Tendsto G atTop (𝓝 x) ∧ ∀ᶠ R in atTop,
      let w := col R (G R) 0
      w.projected c = 0 ∧ (w.du 1 L).re ≠ 0 ∧
      (∀ θ, middleValue L (s+1) w.packed θ = 0) ∧
      AnalyticAt ℝ (fun t => rotate t (G R)) 0 ∧ Walls L (s+1) (G R) := by
  let F := observe hL hs K c ∘ q
  have hf : AnalyticAt ℝ F (x,0,r.base) :=
    (observe_analytic hL hs K c (readout v) v.valid).comp_of_eq ha he
  have hf0 : F (x,0,r.base) = 0 := by
    unfold F
    rw [Function.comp_apply,he]
    exact hz
  obtain ⟨g,hg,hb⟩ := branch F x r.base hf hf0 A hA
  let G := fun R => g (r.physical hn R)
  let w := fun R => col R (G R) 0
  have hp := r.radius_limit hn
  have hG : Tendsto G atTop (𝓝 x) := hg.comp hp
  have hm := (tendsto_id.prodMk hG).eventually realize
  have eq : ∀ᶠ R in atTop, q (G R,0,r.physical hn R) = readout (w R) := by
    filter_upwards [hm] with R h
    simpa only [start,w,id_eq] using! h.self_of_nhds.1
  have hq : Tendsto (fun R => readout (w R)) atTop (𝓝 (readout v)) := by
    have h := ha.continuousAt.tendsto
    rw [he] at h
    exact (h.comp (hG.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hp))).congr' eq
  have hslope := slope_nonzero w v (continuous_fst.continuousAt.tendsto.comp hq)
    ((continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hq)
    ((continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hq) hd
  refine ⟨G,hG,?_⟩
  filter_upwards [hm,eq,hslope,hp.eventually hb,
    (hG.norm.const_mul (2 * traceBound (s+1))).eventually (gt_mem_nhds small)]
    with R h heq hne hb' hsmall
  have hz' : (w R).projected c = 0 := by
    have hh : observe hL hs K c (q (G R,0,r.physical hn R)) = 0 := hb'.1
    rw [heq] at hh
    exact hh
  obtain ⟨hall,hmid⟩ := (w R).exact_zero hc hz' hne
  have horbit : AnalyticAt ℝ (fun t => rotate t (G R)) 0 := by
    apply hb'.2
    filter_upwards [h] with t ht
    change observe hL hs K c (q (rotate t (G R),t,r.physical hn R)) = 0
    simp only [id_eq] at ht
    rw [ht.1]
    exact zero_projection hc (col R (G R) t) (fun j => ht.2 j (hall j))
  exact ⟨hz',hne,hmid,horbit,fun _ hσ _ ha' => immersion hσ hr ha' hsmall horbit⟩

end Rotating.Orbits
#print axioms Rotating.Orbits.finite_walls
