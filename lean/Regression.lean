import Rotating.RadialKernel
import Rotating.Strip
import Rotating.Orbit
import FPW.ModeBanach
import Mathlib.Analysis.Normed.Group.FunctionSeries

open Rotating Real
noncomputable section

/-- 7 → 5 uses m=3. 5 → 3 then uses m=1. The order matters. -/
example (u : ℝ) :
    step 1 (step 3 (fun _ => 1)) u = 1 - 8*u*(1-u) := by
  have h : step 3 (fun _ => 1) = fun x => 1 - 2*x := funext (step_one 3)
  have hd : HasDerivAt (fun x : ℝ => 1-2*x) (0-2*1) u :=
    (hasDerivAt_const u (1:ℝ)).sub ((hasDerivAt_id' u).const_mul 2)
  rw [h,step,hd.deriv]
  norm_num
  ring

example {a : ℕ → ℝ} {g : ℕ → ℝ → ℂ} (h : RadialData a g)
    {D H : ℝ} (hd : 0 < D) (hh : 0 < H) :
    meridianIntegral a (sampled g) 7 (fun _ => 1) D H =
    meridianIntegral a (sampled g) 3 (step 1 (step 3 (fun _ => 1))) D H := by
  exact (h.data.lower (n := 5) (by decide) Generated.one hd hh).trans
    (h.data.lower (n := 3) (by decide) (Generated.next 3 Generated.one) hd hh)
namespace Rotating.OrbitCheck
open FPW FPW.ModeBanach Filter Topology Set
open scoped ComplexConjugate

theorem start (g : Space) : rotate 0 g = g := by
  refine Prod.ext rfl ?_
  apply lp.ext
  funext n
  change conj (wallPhase 0)^(n+1) • g.2 n = _
  simp [wallPhase]

/-- Strong continuity for the fixed shape, without differentiating
the translation group on an arbitrary Sobolev input. -/
theorem orbit_cont (g : Space) : ContinuousAt (fun t => rotate t g) 0 := by
  let a (n : ℕ) (t : ℝ) := ‖conj (wallPhase t)^(n+1) • g.2 n - g.2 n‖^2
  have hh (n) : Continuous (a n) := by
    unfold a wallPhase
    fun_prop
  have hsum : Summable (fun n => 4 * ‖g.2 n‖^2) :=
    (tail_iff.mp (lp.memℓp g.2)).mul_left 4
  have bd (n : ℕ) (t : ℝ) : ‖a n t‖ ≤ 4 * ‖g.2 n‖^2 := by
    unfold a
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    have h := norm_sub_le (conj (wallPhase t)^(n+1) • g.2 n) (g.2 n)
    rw [norm_smul,norm_pow,Complex.norm_conj,show ‖wallPhase t‖ = 1 from
      Complex.norm_exp_ofReal_mul_I _,one_pow,one_mul] at h
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by ring)
  have h := continuous_tsum hh hsum bd
  have he (t : ℝ) : ‖(rotate t g).2 - g.2‖ = √(∑' n, a n t) := by
    rw [← Real.sqrt_sq (norm_nonneg ((rotate t g).2 - g.2)),tail_norm_sq]
    rfl
  have hc : Continuous (fun t => ‖(rotate t g).2 - g.2‖) :=
    h.sqrt.congr (fun t => (he t).symm)
  have ht : Tendsto (fun t => (rotate t g).2) (𝓝 0) (𝓝 g.2) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [start,sub_self,norm_zero] using hc.tendsto 0
  rw [ContinuousAt,start]
  exact tendsto_const_nhds.prodMk_nhds ht

theorem rotate_identity {L x : ℝ} {s : ℕ} (hx : x ∈ Icc 0 (2*L)) (hs : 3 ≤ s)
    (a t θ : ℝ) (g : Space) :
    conj (wallPhase t) * recoveredWall a (ev L x s) (rotate t g) θ =
      recoveredWall a (ev L x s) g (θ-t) := by
  have e : wallPhase (θ-t) = wallPhase θ * conj (wallPhase t) := by
    unfold wallPhase
    rw [← Complex.exp_conj,← Complex.exp_add,Complex.ofReal_sub,map_mul,Complex.conj_ofReal,
      Complex.conj_I]
    congr 1
    ring
  rw [recoveredWall,recoveredWall,ev_shift hx hs,e]
  ring

/-- Finite-radius orbit check. The physical rotated observation
must vanish along the shifted shape and be jointly analytic. -/
theorem wall_regular {F : Space × ℝ → Space} (g : Space)
    (hz : ∀ᶠ t in 𝓝 (0:ℝ), F (rotate t g,t) = 0)
    (ha : AnalyticAt ℝ F (g,0)) (A : Space ≃L[ℝ] Space)
    (hd : HasFDerivAt (fun v => F (v,0)) A.toContinuousLinearMap g)
    {L x : ℝ} {s : ℕ} (hx : x ∈ Icc 0 (2*L)) (hs : 3 ≤ s) (a : ℝ) :
    AnalyticOnNhd ℝ (recoveredWall a (ev L x s) g) univ := by
  have h := Rotating.analytic_orbit (orbit_cont g) hz (by rw [start];exact ha) A
    (by rw [start];exact hd)
  intro θ _
  have ht := wallTrace_analyticAt (rot := rotate) (g := g) (ev L x s)
    (fun α t => ev_shift hx hs α t g) h θ
  exact ((analyticAt_const (v := (a:ℂ))).mul (wallPhase_analyticAt θ)).mul
    ((analyticAt_const (v := (1:ℂ))).add ht)

end Rotating.OrbitCheck
#print axioms Rotating.OrbitCheck.orbit_cont
#print axioms Rotating.OrbitCheck.rotate_identity
#print axioms Rotating.OrbitCheck.wall_regular

namespace Rotating.OrbitCheck
open Set

/-- Estimate for a *difference* of two first angular modes on an
interior radial interval. It uses no derivative of an endpoint trace. -/
theorem radial_gap {a b E : ℝ} (hab : a < b) {u v w : ℝ → ℂ}
    (h1 : ∀ x ∈ Icc a b, HasDerivAt u (v x) x)
    (h2 : ∀ x ∈ Icc a b, HasDerivAt v (w x) x)
    (h0 : ∀ x ∈ Icc a b, ‖u x‖ ≤ E) (hw : ∀ x ∈ Icc a b, ‖w x‖ ≤ E) :
    (b-a) * ‖v a‖ ≤ 2*E + (b-a)*E*(b-a) := by
  let z := fun x : ℝ => u x + (↑(b-x):ℂ) * v x
  have hd (x : ℝ) (hx : x ∈ Icc a b) :
      HasDerivAt z ((↑(b-x):ℂ)*w x) x := by
    have ht := (h1 x hx).add (((hasDerivAt_id' x).const_sub b).ofReal_comp.mul (h2 x hx))
    have he : v x + ((↑(-(1:ℝ)):ℂ) * v x + (↑(b-x):ℂ)*w x) = (↑(b-x):ℂ)*w x := by
      push_cast
      ring
    rw [← he]
    exact ht
  have hh (x : ℝ) (hx : x ∈ Icc a b) : ‖(↑(b-x):ℂ)*w x‖ ≤ (b-a)*E := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hx.2)]
    exact mul_le_mul (sub_le_sub_left hx.1 _) (hw x hx) (norm_nonneg _) (sub_nonneg.mpr hab.le)
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (a := a) (b := b)
    (fun x hx => (hd x hx).hasDerivWithinAt) (C := (b-a)*E) (fun x hx => hh x (Ico_subset_Icc_self hx)) b ⟨hab.le,le_rfl⟩
  have he : (↑(b-a):ℂ)*v a = (u b-u a) - (z b - z a) := by
    unfold z
    push_cast
    ring
  have id : (b-a) * ‖v a‖ = ‖(↑(b-a):ℂ)*v a‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hab)]
  rw [id,he]
  have hu : ‖u b - u a‖ ≤ 2*E := by
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (h0 b ⟨hab.le,le_rfl⟩) (h0 a ⟨le_rfl,hab.le⟩))
  exact (norm_sub_le _ _).trans (add_le_add hu h)

end Rotating.OrbitCheck
#print axioms Rotating.OrbitCheck.radial_gap

namespace Rotating.OrbitCheck
open Set FPW FPW.StripPacked Filter Topology
variable {L : ℝ} {s K : ℕ} {hL : 0 < L} {hs : 1 ≤ s}

theorem raw_gap {U V : StripPacked (2*L)} (s : ℕ) (n : ℤ)
    {x : ℝ} (hx : x ∈ Icc 0 (2*L)) :
    ‖raw s U n x - raw s V n x‖ ≤ ‖U - V‖ := by
  have hh : 1 ≤ FPW.StripPacked.weight (2*L) s n x :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (stripBracket_one_le _))
      (stripWeight_freq_ge_one hx n)
  rw [raw_at _ _ _ hx, raw_at _ _ _ hx, ← smul_sub, norm_smul,
    Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hh))]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hh)).trans
    (((U-V) n).norm_coe_le_norm ⟨x,hx⟩ |>.trans (lp.norm_apply_le_norm (by simp) (U-V) n))

def force (u : Column hL hs K) : StripPacked (2*L) :=
  productCLM (by linarith) hs u.coeff (lowerOrder (by linarith) s u.packed)

theorem mode_eq (u : Column hL hs K) (x : ℝ) (hx : x ∈ Ioo 0 (2*L)) :
    HasDerivAt (u.du 1) (u.u 1 x - raw s (force u) 1 x) x := by
  have hi := Ioo_subset_Icc_self hx
  have ht : 0 < 2*L := by linarith
  have he : raw s (force u) 1 x = stripAngularProduct (raw s u.coeff) u.u 1 x := by
    change raw s (product ht hs u.coeff (lowerOrder ht s u.packed)) 1 x = _
    rw [raw_product ht hs _ _ _ hi,stripAngularProduct]
    apply tsum_congr
    intro k
    rw [raw_lowerOrder ht s u.packed _ hi,u.band.2 _ hi]
  rw [he]
  simpa [stripFreq] using u.second 1 x hx

theorem slope_gap (u v : Column hL hs K) :
    let E := ‖u.packed-v.packed‖ + ‖force u-force v‖
    let d := (L+L/2)-L
    d * ‖u.du 1 L - v.du 1 L‖ ≤ 2*E + d*E*d := by
  intro E d
  have hsub : Icc L (L+L/2) ⊆ Ioo 0 (2*L) :=
    fun x hx => ⟨lt_of_lt_of_le hL hx.1,lt_of_le_of_lt hx.2 (by linarith)⟩
  have hv (x) (hx : x ∈ Icc L (L+L/2)) : ‖u.u 1 x-v.u 1 x‖ ≤ ‖u.packed-v.packed‖ := by
    have hi := Ioo_subset_Icc_self (hsub hx)
    rw [← u.band.2 _ hi,← v.band.2 _ hi]
    exact raw_gap _ _ hi
  apply radial_gap (a := L) (b := L+L/2) (E := E) (by linarith)
    (fun x hx => (u.first 1 x (hsub hx)).sub (v.first 1 x (hsub hx)))
    (fun x hx => (mode_eq u x (hsub hx)).sub (mode_eq v x (hsub hx)))
    (fun x hx => (hv x hx).trans (le_add_of_nonneg_right (norm_nonneg _)))
  intro x hx
  rw [sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans
    (add_le_add (hv x hx) (raw_gap _ _ (Ioo_subset_Icc_self (hsub hx))))

end Rotating.OrbitCheck
#print axioms Rotating.OrbitCheck.slope_gap

namespace Rotating.OrbitCheck
open Set FPW FPW.StripPacked Filter Topology
variable {L : ℝ} {s K : ℕ} {hL : 0 < L} {hs : 1 ≤ s}


theorem slope_ne {u v : Column hL hs K}
    (small : let E := ‖u.packed-v.packed‖ + ‖force u-force v‖
             let d := (L+L/2)-L
             2*E + d*E*d < d * |(v.du 1 L).re|) :
    (u.du 1 L).re ≠ 0 := by
  intro h
  have hb := (slope_gap u v).trans_lt small
  have he := Complex.abs_re_le_norm (u.du 1 L - v.du 1 L)
  rw [Complex.sub_re,h,zero_sub,abs_neg] at he
  exact hb.not_ge (mul_le_mul_of_nonneg_left he (by linarith))

end Rotating.OrbitCheck
#print axioms Rotating.OrbitCheck.slope_ne

namespace Rotating.OrbitCheck
open Set FPW FPW.StripPacked Filter Topology
variable {L : ℝ} {s K : ℕ} {hL : 0 < L} {hs : 1 ≤ s}

private theorem bilimit {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} {l : Filter ι} {x y : ι → E} {a b : E}
    (M : E →L[ℂ] E →L[ℂ] E) (N : E →L[ℂ] E)
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) :
    Tendsto (fun i => M (x i) (N (y i))) l (𝓝 (M a (N b))) := by
  have h : Continuous (fun p : E × E => M p.1 (N p.2)) :=
    (M.continuous.comp continuous_fst).clm_apply (N.continuous.comp continuous_snd)
  exact (h.tendsto (a,b)).comp (hx.prodMk_nhds hy)

set_option maxHeartbeats 420000 in
theorem slope_continuity {ι : Type*} {l : Filter ι} (u : ι → Column hL hs K) (v : Column hL hs K)
    (hc : Tendsto (fun i => (u i).coeff) l (𝓝 v.coeff))
    (hl : Tendsto (fun i => (u i).low) l (𝓝 v.low))
    (hz : Tendsto (fun i => (u i).outer) l (𝓝 v.outer)) :
    Tendsto (fun i => (u i).du 1 L) l (𝓝 (v.du 1 L)) := by
  have ht : 0 < 2*L := by linarith
  have hp : Tendsto (fun i => (u i).packed) l (𝓝 v.packed) := by
    let p := (v.coeff,v.low,v.outer)
    have htail := (ContinuousLinearMap.snd ℝ (StripPacked (2*L)) (StripPacked (2*L) × StripEndpoint)).analyticAt p
    have hfirst := (ContinuousLinearMap.fst ℝ (StripPacked (2*L)) (StripPacked (2*L) × StripEndpoint)).analyticAt p
    have hsecond := ((ContinuousLinearMap.fst ℝ (StripPacked (2*L)) StripEndpoint).analyticAt p.2).comp htail
    have hthird := ((ContinuousLinearMap.snd ℝ (StripPacked (2*L)) StripEndpoint).analyticAt p.2).comp htail
    have hh := solution_analyticAt ht hs K hfirst hsecond hthird v.valid
    have hh' := hh.continuousAt.tendsto.comp (hc.prodMk_nhds (hl.prodMk_nhds hz))
    exact hh'
  have hF : Tendsto (fun i => force (u i)) l (𝓝 (force v)) := by
    exact bilimit (productCLM ht hs) (lowerOrder ht s) hc hp
  let d := L+L/2-L
  have hd : 0 < d := by unfold d;linarith
  let E := fun i => ‖(u i).packed-v.packed‖ + ‖force (u i)-force v‖
  have he : Tendsto E l (𝓝 0) := by
    simpa only [sub_self,norm_zero,add_zero] using
      (hp.sub_const v.packed).norm.add (hF.sub_const (force v)).norm
  have hr : Tendsto (fun i => (2*E i + d*E i*d)/d) l (𝓝 0) := by
    simpa only [mul_zero,zero_mul,zero_add,zero_div] using
      ((he.const_mul 2).add ((he.const_mul d).mul_const d)).div_const d
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ hr
  intro i
  rw [le_div_iff₀ hd,mul_comm]
  exact slope_gap (u i) v

theorem slope_nonzero {ι : Type*} {l : Filter ι} (u : ι → Column hL hs K) (v : Column hL hs K)
    (hc : Tendsto (fun i => (u i).coeff) l (𝓝 v.coeff))
    (hl : Tendsto (fun i => (u i).low) l (𝓝 v.low))
    (hz : Tendsto (fun i => (u i).outer) l (𝓝 v.outer))
    (hv : (v.du 1 L).re ≠ 0) :
    ∀ᶠ i in l, ((u i).du 1 L).re ≠ 0 :=
  ((Complex.continuous_re.tendsto _).comp
    (slope_continuity u v hc hl hz)).eventually_ne hv

end Rotating.OrbitCheck
#print axioms Rotating.OrbitCheck.slope_continuity
#print axioms Rotating.OrbitCheck.slope_nonzero
