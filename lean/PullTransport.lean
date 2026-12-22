import PullMass
import ChartEnergy
noncomputable section
namespace Rotating.Energy.Coordinates
open Set MeasureTheory Filter Topology Metric Pull Meridian Mask Shell Weak
open scoped RealInnerProductSpace
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096
variable {Ω V : Set Plane} {F : Plane ≃ₜ Plane} {R : ℝ}

structure Regular (D : MatrixField) (y : Coef) (τ : ℝ) : Prop where
  det : ∀ᵐ x, 0 < detAt D x
  side : ∀ᵐ x, 0 < 1 + τ*y x
  unit : IsUnit (detOp D)
  inverse : IsUnit (1 + τ • multiply y)

variable {M : TurnControl → MatrixField} {Y : TurnControl → Coef} {z : TurnControl}

theorem regular_near (hM : ∀ i j, AnalyticAt ℝ (fun q => M q i j) z)
    (hy : AnalyticAt ℝ Y z) (e : M z = 0) (hz : z.2 = 0) :
    ∀ᶠ q in 𝓝 z, Regular (M q) (Y q) q.2 := by
  have ht : AnalyticAt ℝ (fun q : TurnControl => q.2) z :=
    (ContinuousLinearMap.snd ℝ ((FPW.ModeBanach.Space × ℝ) × Point 2) ℝ).analyticAt _
  filter_upwards [good (D := M) hM hy ht e hz] with q h
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩

theorem test_transport {n : ℕ} {c : ContDiffBump (0:Plane)} {k : Mask} {β : Coef}
    {l : TurnControl → Bundle} (u : H Ω) (w : Wave 2)
    (hF : ContDiff ℝ 1 F) (hi : ContDiff ℝ 1 F.symm)
    (ho : IsOpen Ω) (op : IsOpen V) (hV : Bornology.IsBounded V) (hsub : F ⁻¹' V ⊆ Ω)
    (hk : ∀ x, F x ∈ V → k.a x = 1) (he : EqOn F id (annulus c.rIn c.rOut))
    (ha : Aligned F (M z)) (hr : 0 < R) (hz : z.2 = R⁻¹)
    (hg : Regular (M z) (Y z) z.2)
    (pos : ∀ x ∈ V, 0 < R+x 1)
    (hb : ∀ᵐ x, F x ∈ V → Y z x = F x 1 ∧ β x = 1)
    (hl : l z ∈ space univ)
    (hu : ∀ᵐ x, F x ∈ V → (u.val + l z : Bundle) none x = w (F x))
    (field pot : Square) (hf : ⇑field =ᵐ[volume.restrict V] w)
    (hq : ⇑pot =ᵐ[volume.restrict V] force n R w) :
    Transport c k M Y β l z n u V field pot := by
  intro φ hφ
  obtain ⟨t,hk',he',ht,ht'⟩ := compact_test hF ho hV hsub hk he
    (compact_annulus _ _).measurableSet φ hφ
  refine ⟨t,hk',he',?_⟩
  let v : H univ := ⟨u.val + l z,(space univ).add_mem (full u).property hl⟩
  have hs : HasCompactSupport ⇑φ := hV.isCompact_closure.of_isClosed_subset
    (isClosed_tsupport _) (hφ.trans subset_closure)
  have hw : ∀ᵐ x, F x ∈ V → restrictValue univ v x = field (F x) := by
    filter_upwards [pull_ae hi ((ae_restrict_iff' op.measurableSet).mp hf),hu] with x hh hx
    exact fun h => (hx h).trans (hh h).symm
  rw [hz] at hg
  have H := physical_energy hF hi ha hg.det hg.unit v φ hs hφ t ht' field hw
  have B := physical_mass hF ha hg.det n hr (Y z) β hg.side hg.inverse op.measurableSet pos
    hb v φ hφ t ht w hu field pot hf hq
  rw [form_apply,hz]
  change energy (M z) v t + ⟪volumePart (M z) (strength n) R⁻¹ (Y z) β
    (restrictValue univ v),restrictValue Ω t⟫ = _
  rw [H,B,inner_sub_left]
  abel

end Rotating.Energy.Coordinates
#print axioms Rotating.Energy.Coordinates.test_transport
