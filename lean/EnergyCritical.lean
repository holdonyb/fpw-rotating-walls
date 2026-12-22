import EnergyMass
import EnergyBand

noncomputable section
namespace Rotating.Energy
open MeasureTheory Shell Metric Filter Topology FPW FPW.ModeBanach FPW.StripPacked EndTrace Weak
open scoped ComplexConjugate
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096

variable (Ω : Set Plane)

def reversed (r : Annuli) : Bands r.Outer r.Inner where
  D := ⟨fun p => ‖p.1.val - p.2.val‖, by fun_prop⟩
  y := r.bands.z
  z := r.bands.y
  lo := r.bands.lo
  hi := r.bands.hi
  M := r.bands.M
  pos := r.bands.pos
  sep := by
    intro p
    change ‖p.1.val - p.2.val‖ ∈ _
    rw [norm_sub_rev]
    exact r.bands.sep (p.2,p.1)
  left := r.bands.right
  right := r.bands.left

def inward (r : Annuli) := tests Ω (compact_annulus r.a r.b)
def outward (r : Annuli) := data Ω (compact_annulus r.c r.d)

def collar (r : Annuli) (η : Coeff r.Outer) (γ : Coeff r.Inner) :=
  correction (reversed r) η γ (tests Ω (compact_annulus r.c r.d))
    (data Ω (compact_annulus r.a r.b))

theorem test_ae {K : Set Plane} (h : IsCompact K) (u : H Ω) :
    ∀ᵐ z ∂area K, (tests Ω h).val u z = conj (restrictValue Ω u z.val) ∧
      (tests Ω h).dx u z = conj (derivative Ω 0 u z.val) ∧
      (tests Ω h).dy u z = conj (derivative Ω 1 u z.val) := by
  have aux (f : Square) : (bar K (read h f) : K → ℂ) =ᵐ[area K] fun z => conj (f z.val) := by
    filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLpL (read h f),take1_eq h f]
      with z h1 h2
    exact h1.trans (congrArg (fun a : ℂ => conj a) h2)
  exact (aux _).and ((aux _).and (aux _))

def analyticForm {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (a : (Space × Point 2) × ℝ → V →L[ℝ] Dual V) (x : Space) : Prop :=
  AnalyticAt ℝ a ((x,0),0)

theorem energy_critical (hΩ : Bornology.IsBounded Ω) (r r' : Annuli)
    (η : Coeff r'.Outer) (γ : Coeff r'.Inner)
    (a : (Space × Point 2) × ℝ → (H Ω) →L[ℝ] Dual (H Ω)) (b : (Space × Point 2) × ℝ → Dual (H Ω))
    (c : Coeff r.Inner) (χ : Coeff r.Outer)
    (x : Space) (ha : analyticForm a x) (hb : AnalyticAt ℝ b ((x,0),0))
    (base : a ((x,0),0) = helm Ω)
    (unique : ∀ u, a ((x,0),0) u = (collar Ω r' η γ) u → u = 0)
    (planar : ∀ᶠ q in 𝓝 (x,0), ∀ u v, ((a (q,0) - (collar Ω r' η γ)) u = weakSource c (inward Ω r) v ∨
        (a (q,0) - (collar Ω r' η γ)) u = b (q,0) + weakSource c (inward Ω r) v) →
      ∀ z : r.Inner, (∫ y, green 2 ‖z.val-y.val‖ * comm χ (outward Ω r) u y ∂area (annulus r.c r.d)) = 0)
    {n : ℕ} (hn : 3 ≤ n)
    {j K : ℕ} {L : ℝ} (hL : 0 < L) (hj : 1 ≤ j) (factor : ℝ)
    (T : (H Ω) →L[ℝ] StripEndpoint) (P : (H Ω) →L[ℝ] StripPacked (2*L))
    {g : Space × r.Params → Frame} {v : Space × r.Params → StripPacked (2*L)}
    (hg : ∀ q, q < j+1 → ∀ i, AnalyticAt ℝ (fun p => g p q i) (x,r.base))
    (hv : AnalyticAt ℝ v (x,r.base))
    (adm : Admissible (by linarith : 0 < 2*L) hj K (v (x,r.base))) :
    ∃ u : (Space × Point 2) × r.Params → (H Ω) × C(r.Inner,ℂ),
      AnalyticAt ℝ u ((x,0),r.base) ∧
      (∀ᶠ q in 𝓝 (x,0), (u (q,r.base)).2 = 0 ∧ (a (q,0) - (collar Ω r' η γ)) (u (q,r.base)).1 = b (q,0)) ∧
      (∀ᶠ z : ℝ × (Space × Point 2) in atTop ×ˢ 𝓝 (x,0),
        let p := (z.2,r.physical hn z.1)
        a (z.2,z.1⁻¹) (u p).1 - (collar Ω r' η γ) (u p).1 - weakSource c (inward Ω r) (u p).2 = b (z.2,z.1⁻¹) ∧
        ∀ w : r.Inner, (u p).2 w = ∫ y, propagation n z.1 ‖w.val-y.val‖
          (w.val 1) (y.val 1) * comm χ (outward Ω r) (u p).1 y ∂area (annulus r.c r.d)) ∧
      let field := fun p => (u p).1
      let low := fun p : Space × r.Params => P (field ((p.1,0),p.2))
      let q := EndTrace.data (L := L) (j+1) T (field ∘ r.shift) g v low
      let F := Rotating.observe hL hj K factor ∘ q
      AnalyticAt ℝ q (x,r.base) ∧ AnalyticAt ℝ F (x,r.base) ∧
      ∃ δ C : ℝ, 0 < δ ∧ ∀ᶠ R : ℝ in atTop, ∀ y ∈ ball x δ,
        dist (jet F (y,r.physical hn R)) (jet F (y,r.base)) ≤ C / Real.sqrt R := by
  obtain ⟨hm,hc⟩ := shifted Ω hΩ
  rw [← base] at hc
  exact zero_critical r a b (mass Ω + mass Ω) (collar Ω r' η γ) c χ
    (inward Ω r) (outward Ω r) x ha hb hm
    (correction_compact (reversed r') η γ (tests Ω (compact_annulus r'.c r'.d))
      (data Ω (compact_annulus r'.a r'.b))) hc unique planar hn hL hj factor T P hg hv adm

end Rotating.Energy
#print axioms Rotating.Energy.test_ae
#print axioms Rotating.Energy.energy_critical
