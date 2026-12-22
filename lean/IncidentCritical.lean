import IncidentFamily
noncomputable section
namespace Rotating.Energy
open MeasureTheory Shell Metric Filter Topology FPW FPW.ModeBanach FPW.StripPacked EndTrace Weak
open scoped ComplexConjugate
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096

variable (Ω : Set Plane)
theorem incident_critical (hΩ : Bornology.IsBounded Ω) (r r' : Annuli)
    (η : Coeff r'.Outer) (γ : Coeff r'.Inner)
    {n : ℕ} (hn : 3 ≤ n) {W : Type} [TopologicalSpace W] [CompactSpace W]
    (proj : C(Plane,W)) (cut : Bundle) (D : Control → MatrixField)
    (a y : Control → C(W,ℝ)) (β : Coef)
    (c : Coeff r.Inner) (χ : Coeff r.Outer)
    (x : Space)
    (hD : ∀ i j, AnalyticAt ℝ (fun z => D z i j) ((x,0),0))
    (ha : AnalyticAt ℝ a ((x,0),0)) (hy : AnalyticAt ℝ y ((x,0),0))
    (e : D ((x,0),0) = 0)
    (unique : ∀ u, helm Ω u = (collar Ω r' η γ) u → u = 0)
    (planar : ∀ l : Control → Bundle, (∀ᶠ z in 𝓝 ((x,0),0), Incident.consistent proj cut (((n:ℝ)-2)/2)
      z.2 (D z) (a z) (y z) (l z)) →
      ∀ᶠ q in 𝓝 (x,0), ∀ u v, ((equation Ω n D (fun z => Incident.embed proj (y z)) β (q,0) - (collar Ω r' η γ)) u = weakSource c (inward Ω r) v ∨
        (equation Ω n D (fun z => Incident.embed proj (y z)) β (q,0) - (collar Ω r' η γ)) u = datum Ω n D (fun z => Incident.embed proj (y z)) β l (q,0) + weakSource c (inward Ω r) v) →
      ∀ z : r.Inner, (∫ y, green 2 ‖z.val-y.val‖ * comm χ (outward Ω r) u y ∂area (annulus r.c r.d)) = 0)
    {j K : ℕ} {L : ℝ} (hL : 0 < L) (hj : 1 ≤ j) (factor : ℝ)
    (T : (H Ω) →L[ℝ] StripEndpoint) (P : (H Ω) →L[ℝ] StripPacked (2*L))
    {g : Space × r.Params → Frame} {v : Space × r.Params → StripPacked (2*L)}
    (hg : ∀ q, q < j+1 → ∀ i, AnalyticAt ℝ (fun p => g p q i) (x,r.base))
    (hv : AnalyticAt ℝ v (x,r.base))
    (adm : Admissible (by linarith : 0 < 2*L) hj K (v (x,r.base))) :
    ∃ l : Control → Bundle, AnalyticAt ℝ l ((x,0),0) ∧
      (∀ᶠ z in 𝓝 ((x,0),0), Incident.consistent proj cut (((n:ℝ)-2)/2)
      z.2 (D z) (a z) (y z) (l z)) ∧
    ∃ u : (Space × Point 2) × r.Params → (H Ω) × C(r.Inner,ℂ),
      AnalyticAt ℝ u ((x,0),r.base) ∧
      (∀ᶠ q in 𝓝 (x,0), (u (q,r.base)).2 = 0 ∧ (equation Ω n D (fun z => Incident.embed proj (y z)) β (q,0) - (collar Ω r' η γ)) (u (q,r.base)).1 = datum Ω n D (fun z => Incident.embed proj (y z)) β l (q,0)) ∧
      (∀ᶠ z : ℝ × (Space × Point 2) in atTop ×ˢ 𝓝 (x,0),
        let p := (z.2,r.physical hn z.1)
        equation Ω n D (fun z => Incident.embed proj (y z)) β (z.2,z.1⁻¹) (u p).1 - (collar Ω r' η γ) (u p).1 - weakSource c (inward Ω r) (u p).2 = datum Ω n D (fun z => Incident.embed proj (y z)) β l (z.2,z.1⁻¹) ∧
        ∀ w : r.Inner, (u p).2 w = ∫ y, propagation n z.1 ‖w.val-y.val‖
          (w.val 1) (y.val 1) * comm χ (outward Ω r) (u p).1 y ∂area (annulus r.c r.d)) ∧
      let field := fun p => (u p).1
      let low := fun p : Space × r.Params => P (field ((p.1,0),p.2))
      let q := EndTrace.data (L := L) (j+1) T (field ∘ r.shift) g v low
      let F := Rotating.observe hL hj K factor ∘ q
      AnalyticAt ℝ q (x,r.base) ∧ AnalyticAt ℝ F (x,r.base) ∧
      ∃ δ C : ℝ, 0 < δ ∧ ∀ᶠ R : ℝ in atTop, ∀ y ∈ ball x δ,
        dist (jet F (y,r.physical hn R)) (jet F (y,r.base)) ≤ C / Real.sqrt R := by
  have ht : AnalyticAt ℝ (fun z : Control => z.2) ((x,0),0) :=
    (ContinuousLinearMap.snd ℝ (Space × Point 2) ℝ).analyticAt _
  obtain ⟨l,hl,hl'⟩ := Incident.family proj cut (((n:ℝ)-2)/2) (D := D) hD ht ha hy rfl
  have hy' : AnalyticAt ℝ (fun z => Incident.embed proj (y z)) ((x,0),0) :=
    post (U := C(W,ℝ)) (W := Coef) (Incident.embed proj) hy
  exact ⟨l,hl,hl',deformed_critical Ω hΩ r r' η γ hn D (fun z => Incident.embed proj (y z))
    β l c χ x hD hy' hl e unique (planar l hl') hL hj factor T P hg hv adm⟩

end Rotating.Energy
#print axioms Rotating.Energy.incident_critical
