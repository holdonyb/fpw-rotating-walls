import CurveActual
noncomputable section
namespace Rotating.Energy.Meridian
open Set Filter Topology FPW FPW.StripPacked Circle MeasureTheory TraceReader EndTrace
open scoped Real
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 85000
set_option synthInstance.maxSize 4096

abbrev InteriorSmooth (V : Set Plane) (w : Wave 2) :=
  ∀ x ∈ V, ContDiffAt ℝ (↑(⊤:ℕ∞)) w x

variable {μ τ r L : ℝ} {Ω V : Set Plane} {F : Plane ≃ₜ Plane} {δ : Smooth}
    {u : H Ω} {w : Wave 2} {p : Surface L}

theorem full_incoming (μ : ℝ) {x : Plane} (hp : 0 < 1+τ*x 1) :
    ContDiffAt ℝ (↑(⊤:ℕ∞)) (incoming μ τ) x := by
  have h : ContDiffAt ℝ (↑(⊤:ℕ∞)) (fun z : Plane => 1+τ*z 1) x := by fun_prop
  have h1 := Complex.ofRealCLM.contDiff.contDiffAt.comp x (h.rpow_const_of_ne (p := μ) hp.ne')
  have h2 : ContDiffAt ℝ (↑(⊤:ℕ∞)) (fun z : Plane => (z 0 : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x
      (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ).contDiff.contDiffAt
  exact h1.mul ((contDiffAt_const (c := Complex.I)).mul h2).cexp

theorem State.smooth_total (h : State μ τ r Ω V F δ u w) (ho : IsOpen V)
    (hs : ContDiffOn ℝ (↑(⊤:ℕ∞)) (w - incoming μ τ) V) : InteriorSmooth V w := by
  intro x hx
  have h1 := hs.contDiffAt (ho.mem_nhds hx)
  have h2 := full_incoming μ (h.axis _ (subset_closure hx))
  simpa only [Pi.sub_apply,sub_add_cancel] using h1.add h2

def ordered (w : Wave 2) : Index → Wave 2
  | [] => w
  | i::ν => partialD i (ordered w ν)

theorem InteriorSmooth.ordered_all (h : InteriorSmooth V w) (c : ℂ) (ν : Index) :
    InteriorSmooth V (ordered (c • w) ν) := by
  induction ν with
  | nil => exact fun x hx => (contDiffAt_const (c := c)).mul (h x hx)
  | cons i ν ih =>
    intro x hx
    exact ((ih x hx).fderiv_right (by simp : (↑(⊤:ℕ∞) : WithTop ℕ∞)+1 ≤ ↑(⊤:ℕ∞))).clm_apply
      contDiffAt_const

variable {X Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem translated_end (c : ℂ) (hs : InteriorSmooth V w)
    {s : ℕ} {x : X} {u : X × Point 2 → Y}
    (T : Y →L[ℝ] StripEndpoint) (hu : AnalyticAt ℝ u (x,0)) {g : Frame}
    (p d : ℝ → Point 2) (hd : ∀ t, HasDerivAt p (d t) t)
    (v : Fin 2 → ℝ → ℂ) (hv : ∀ i t, v i t = (d t i : ℂ))
    (hc : ∀ i, Continuous (v i)) (hp : ∀ i, Function.Periodic (v i) (2*π))
    (ht : ∀ q, q < s → ∀ i k, tangent q (g q i) k = mean k (v i))
    (hper : p (2*π) = p 0)
    (base : ∀ᶠ h in 𝓝 (0 : Point 2), (∀ t, p t + h ∈ V) ∧
      ∀ j, T (u (x,h)) j = mean j (fun t => c * w (p t + h))) :
    endpoint s (tower g (EndTrace.collar T u x) s []) = fun n => mean n (fun t => c * w (p t)) := by
  apply ordered_trace T hu p d hd v hv hc hp ht (ordered (c • w)) _ _ hper
  · exact fun j => base.mono (fun _ h => h.2 j)
  · exact fun ν _ => base.mono (fun _ h t => (hs.ordered_all c ν _ (h.1 t)).continuousAt)
  intro ν _
  exact base.mono (fun _ h t =>
    ⟨(hs.ordered_all c ν _ (h.1 t)).differentiableAt (by simp),fun _ => rfl⟩)

end Rotating.Energy.Meridian
#print axioms Rotating.Energy.Meridian.State.smooth_total
#print axioms Rotating.Energy.Meridian.translated_end
