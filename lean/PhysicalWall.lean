import MiddleField

noncomputable section
namespace Rotating.Circle
open Filter Topology Set MeasureTheory FPW FPW.StripPacked EndTrace
open scoped ComplexConjugate Real

theorem real_mean {v : ℝ → ℂ} (hv : ∀ t, conj (v t) = v t) (j : ℤ) :
    mean (-j) v = conj (mean j v) := by
  have h (t : ℝ) : weight (-j) t = conj (weight j t) := by
    rw [weight,weight,oscExp,oscExp,← Complex.exp_conj]
    simp
  unfold mean
  simp only [intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2*π)]
  rw [map_div₀,Complex.conj_ofReal,← integral_conj]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  simp only [map_mul,h,hv]

theorem terminal_curve {s : ℕ} {g : Frame} {z : Samples}
    (p d : ℝ → Point 2) (hd : ∀ t, HasDerivAt p (d t) t)
    (v : Fin 2 → ℝ → ℂ) (hv : ∀ i t, v i t = (d t i : ℂ))
    (hc : ∀ i, Continuous (v i)) (hp : ∀ i, Function.Periodic (v i) (2*π))
    (ht : ∀ q, q < s → ∀ i k, tangent q (g q i) k = mean k (v i))
    (W : Index → Wave 2) (hW : ∀ ν : Index, ν.length < s → ∀ t, DifferentiableAt ℝ (W ν) (p t))
    (he : ∀ ν : Index, ν.length < s → ∀ i t, partialD i (W ν) (p t) = W (i::ν) (p t))
    (hw : ∀ ν : Index, ν.length ≤ s → Continuous (fun t => W ν (p t)))
    (hper : p (2*π) = p 0)
    (hbase : ∀ ν : Index, ν.length ≤ s → endpoint 0 (z ν) =
      fun n => mean n (fun t => W ν (p t))) :
    endpoint s (tower g z s []) = fun n => mean n (fun t => W [] (p t)) := by
  refine recover_trace (fun ν t => W ν (p t)) v hw hc (fun _ _ => by rw [hper])
    ?_ ?_ hbase
  · intro ν hν t
    simpa only [hv,he ν hν] using curve_derivative (hd t) (hW ν hν t)
  · intro q hq i
    exact reconstruct (hc i) (hp i) (ht q hq i) (tangent_bound q (g q i)).1

variable {L : ℝ} {s K n : ℕ} {C low : StripPacked (2*L)}
  {U Ux Uxx Ut Utt V : Function2} {Z : StripEndpoint}

theorem trial_from_cylinder {k : ℝ} {d : Point n} {D E : Set (Point n)} {f F : Wave n}
    (hL : 0 < L) (hs : 1 ≤ s) (h : Cylinder L V U Ux Uxx Ut Utt)
    (ha : Admissible (by linarith : 0 < 2*L) hs K C)
    (hV : ∀ x ∈ Icc 0 (2*L), Continuous (V x) ∧ Function.Periodic (V x) (2*π) ∧
      ∀ t, conj (V x t) = V x t)
    (hm : ∀ x ∈ Icc 0 (2*L), ∀ j, raw s C j x = mean j (V x))
    (hl : ∀ j, EqOn (raw (s+1) low j) (stripLower K (mode U) j) (Icc 0 (2*L)))
    (hz : endpoint (s+1) Z = fun j => mode U j (2*L))
    (hzero : ∀ t, U 0 t = 0) (slope : (mean 1 (Ux L)).re ≠ 0)
    (hD : D.Nonempty) (hne : D ⊂ E) (hcl : closure D ⊂ closure E)
    (hphys : solves k d D f F)
    (legal : (∀ t, U L t = 0) → admissible D ∧ admissible E)
    (wall : ∀ x ∈ frontier E, x ∈ frontier D ∨
      ∃ (t : ℝ) (a : ℂ), a ≠ 0 ∧ total k d f x = a * U L t) :
    ∃ w : Trial k d hL hs K,
      (C,low,Z) = (w.column.coeff,w.column.low,w.column.outer) := by
  have hp : Represents s C V :=
    potential_expansion (fun x hx => ⟨(hV x (Ioo_subset_Icc_self hx)).1,
      (hV x (Ioo_subset_Icc_self hx)).2.1⟩)
      (fun x hx => hm x (Ioo_subset_Icc_self hx)) hL hs
  have hr (j) (x) (hx : x ∈ Icc 0 (2*L)) : raw s C (-j) x = conj (raw s C j x) := by
    rw [hm x hx,hm x hx,real_mean (hV x hx).2.2]
  let w := h.column (hL := hL) hp ha hr hl hz hzero
  have hi : L ∈ Icc 0 (2*L) := ⟨hL.le,by linarith⟩
  have he := middle_field w (continuous_slice h.cont hi) (h.period _ hi) (fun _ => rfl)
  refine ⟨⟨D,E,f,F,hD,hne,hcl,hphys,w,?_,slope,?_⟩,rfl⟩
  · exact fun ht => legal (fun t => (he t).symm.trans (ht t))
  · intro x hx
    rcases wall x hx with h'|⟨t,a,h',e⟩
    · exact Or.inl h'
    · exact Or.inr ⟨t,a,h',by rwa [he]⟩

end Rotating.Circle
#print axioms Rotating.Circle.terminal_curve
#print axioms Rotating.Circle.trial_from_cylinder
