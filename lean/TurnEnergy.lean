import TurnLimit
noncomputable section
namespace Rotating.Energy
open MeasureTheory Shell Metric Filter Topology FPW FPW.ModeBanach FPW.StripPacked EndTrace Weak
open scoped ComplexConjugate
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096

abbrev TurnControl := ((Space × ℝ) × Point 2) × ℝ
variable (Ω : Set Plane)
def turnEquation (n : ℕ) (D : TurnControl → MatrixField) (y : TurnControl → Coef) (β : Coef)
    (z : TurnControl) : H Ω →L[ℝ] Dual (H Ω) :=
  weakOp (space Ω).subtypeL (principalPart (D z))
    (volumePart (D z) (strength n) z.2 (y z) β)

def turnDatum (n : ℕ) (D : TurnControl → MatrixField) (y : TurnControl → Coef) (β : Coef)
    (l : TurnControl → Bundle) (z : TurnControl) : Dual (H Ω) :=
  lifting (space Ω).subtypeL (principalPart (D z))
    (volumePart (D z) (strength n) z.2 (y z) β) (l z)


theorem turn_energy (hΩ : Bornology.IsBounded Ω) (r r' : Annuli)
    (η : Coeff r'.Outer) (γ : Coeff r'.Inner)
    {n : ℕ} (hn : 3 ≤ n) {W : Type} [TopologicalSpace W] [CompactSpace W]
    (proj : C(Plane,W)) (cut : Bundle) (D : TurnControl → MatrixField)
    (a y : TurnControl → C(W,ℝ)) (β : Coef)
    (c : Coeff r.Inner) (χ : Coeff r.Outer)
    (x : Space)
    (hD : ∀ i j, AnalyticAt ℝ (fun z => D z i j) (((x,0),0),0))
    (ha : AnalyticAt ℝ a (((x,0),0),0)) (hy : AnalyticAt ℝ y (((x,0),0),0))
    (e : D (((x,0),0),0) = 0)
    (unique : ∀ u, helm Ω u = (collar Ω r' η γ) u → u = 0)
    (planar : ∀ l : TurnControl → Bundle, (∀ᶠ z in 𝓝 (((x,0),0),0), Incident.consistent proj cut (((n:ℝ)-2)/2)
      z.2 (D z) (a z) (y z) (l z)) →
      ∀ᶠ q in 𝓝 ((x,0),0), ∀ u v, ((turnEquation Ω n D (fun z => Incident.embed proj (y z)) β (q,0) - (collar Ω r' η γ)) u = weakSource c (inward Ω r) v ∨
        (turnEquation Ω n D (fun z => Incident.embed proj (y z)) β (q,0) - (collar Ω r' η γ)) u = turnDatum Ω n D (fun z => Incident.embed proj (y z)) β l (q,0) + weakSource c (inward Ω r) v) →
      ∀ z : r.Inner, (∫ y, green 2 ‖z.val-y.val‖ * comm χ (outward Ω r) u y ∂area (annulus r.c r.d)) = 0)
    {j K : ℕ} {L : ℝ} (hL : 0 < L) (hj : 1 ≤ j) (factor : ℝ)
    (T : (H Ω) →L[ℝ] StripEndpoint) (P : (H Ω) →L[ℝ] StripPacked (2*L))
    {g : Space × r.Turn → Frame} {v : Space × r.Turn → StripPacked (2*L)}
    (hg : ∀ q, q < j+1 → ∀ i, AnalyticAt ℝ (fun p => g p q i) (x,0,r.base))
    (hv : AnalyticAt ℝ v (x,0,r.base))
    (adm : Admissible (by linarith : 0 < 2*L) hj K (v (x,0,r.base))) :
    ∃ l : TurnControl → Bundle, AnalyticAt ℝ l (((x,0),0),0) ∧
      (∀ᶠ z in 𝓝 (((x,0),0),0), Incident.consistent proj cut (((n:ℝ)-2)/2)
      z.2 (D z) (a z) (y z) (l z)) ∧
    ∃ u : ((Space × ℝ) × Point 2) × r.Params → (H Ω) × C(r.Inner,ℂ),
      AnalyticAt ℝ u (((x,0),0),r.base) ∧
      (∀ᶠ q in 𝓝 ((x,0),0), (u (q,r.base)).2 = 0 ∧ (turnEquation Ω n D (fun z => Incident.embed proj (y z)) β (q,0) - (collar Ω r' η γ)) (u (q,r.base)).1 = turnDatum Ω n D (fun z => Incident.embed proj (y z)) β l (q,0)) ∧
      (∀ᶠ z : ℝ × ((Space × ℝ) × Point 2) in atTop ×ˢ 𝓝 ((x,0),0),
        let p := (z.2,r.physical hn z.1)
        turnEquation Ω n D (fun z => Incident.embed proj (y z)) β (z.2,z.1⁻¹) (u p).1 - (collar Ω r' η γ) (u p).1 - weakSource c (inward Ω r) (u p).2 = turnDatum Ω n D (fun z => Incident.embed proj (y z)) β l (z.2,z.1⁻¹) ∧
        ∀ w : r.Inner, (u p).2 w = ∫ y, propagation n z.1 ‖w.val-y.val‖
          (w.val 1) (y.val 1) * comm χ (outward Ω r) (u p).1 y ∂area (annulus r.c r.d)) ∧
      let field := fun p => (u p).1
      let low := fun p : Space × r.Turn => P (field (((p.1,p.2.1),0),p.2.2))
      let q := EndTrace.data (L := L) (j+1) T (field ∘ r.turnShift) g v low
      let F := Rotating.observe hL hj K factor ∘ q
      AnalyticAt ℝ q (x,0,r.base) ∧ AnalyticAt ℝ F (x,0,r.base) ∧
      ∃ δ C : ℝ, 0 < δ ∧ ∀ᶠ R : ℝ in atTop, ∀ y ∈ ball x δ,
        dist (jet F (y,0,r.physical hn R)) (jet F (y,0,r.base)) ≤ C / Real.sqrt R := by
  have ht : AnalyticAt ℝ (fun z : TurnControl => z.2) (((x,0),0),0) :=
    (ContinuousLinearMap.snd ℝ ((Space × ℝ) × Point 2) ℝ).analyticAt _
  obtain ⟨l,hl,hl'⟩ := Incident.family proj cut (((n:ℝ)-2)/2) (D := D) hD ht ha hy rfl
  have hy' : AnalyticAt ℝ (fun z => Incident.embed proj (y z)) (((x,0),0),0) :=
    post (U := C(W,ℝ)) (W := Coef) (Incident.embed proj) hy
  let Y := fun z => Incident.embed proj (y z)
  let A := turnEquation Ω n D Y β
  let b := turnDatum Ω n D Y β l
  have h0 : A (((x,0),0),0) = helm Ω := by
    unfold A turnEquation
    rw [e]
    exact pull_base Ω _ _ _
  obtain ⟨hA,hb⟩ := pull_analytic (space Ω).subtypeL (strength n) β (D := D)
    hD hy' ht e rfl hl
  obtain ⟨hm,hc⟩ := shifted Ω hΩ
  rw [← h0] at hc
  obtain ⟨u,hu,hbase,hR,_⟩ := zero_family r A b (mass Ω + mass Ω) (collar Ω r' η γ) c χ
    (inward Ω r) (outward Ω r) ((x,0),0) hA hb hm
    (correction_compact (reversed r') η γ (tests Ω (compact_annulus r'.c r'.d))
      (data Ω (compact_annulus r'.a r'.b))) hc (by rwa [h0]) (planar l hl') hn
  exact ⟨l,hl,hl',u,hu,hbase,hR,r.turn_limit hn hL hj factor T P hg
    (((ContinuousLinearMap.fst ℝ (H Ω) C(r.Inner,ℂ)).analyticAt _).comp hu) hv adm⟩

end Rotating.Energy
#print axioms Rotating.Energy.turn_energy
