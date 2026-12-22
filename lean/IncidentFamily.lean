import IncidentJet

noncomputable section
namespace Rotating.Incident
open Energy MeasureTheory Filter Topology
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1500000
variable {K : Type} [TopologicalSpace K] [CompactSpace K]
    (p : C(Plane,K)) (v : Bundle)

def consistent (μ t : ℝ) (D : MatrixField) (a y : C(K,ℝ)) (l : Bundle) : Prop :=
  (∀ u, 0 < 1+t*y u) ∧
  (⇑(l none) =ᵐ[volume] fun u => incidentValue μ t (a (p u)) (y (p u)) * v none u) ∧
  ∀ i, ⇑(l (some i)) =ᵐ[volume] fun u =>
    incidentSlope μ t (a (p u)) (y (p u)) (jacValue D 0 i u) (jacValue D 1 i u)
      (v none u) (v (some i) u)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}
  {D : X → MatrixField} {t : X → ℝ} {a y : X → C(K,ℝ)}

/-- The value and all first derivatives of the signed incident lifting
are realized in one analytic map to the energy bundle. -/
theorem family (μ : ℝ)
    (hD : ∀ i j, AnalyticAt ℝ (fun z => D z i j) x)
    (ht : AnalyticAt ℝ t x) (ha : AnalyticAt ℝ a x)
    (hy : AnalyticAt ℝ y x) (e : t x = 0) :
    ∃ l : X → Bundle, AnalyticAt ℝ l x ∧
      ∀ᶠ z in 𝓝 x, consistent p v μ (t z) (D z) (a z) (y z) (l z) := by
  obtain ⟨W,hW,h⟩ := wave ht hy ha e
  refine ⟨_,analytic_data p v μ (D := D) hD ht (hW μ) (hW (μ-1)),?_⟩
  filter_upwards [h] with z hz
  refine ⟨fun u => (hz u).1,?_,?_⟩
  · exact (attach_ae p (v none) (W μ z)).trans (Eventually.of_forall fun u => by
      dsimp only
      rw [(hz (p u)).2 μ]
      rfl)
  intro i
  exact (gradient_ae p v (D z) (t z) μ (W μ z) (W (μ-1) z) i).trans
    (Eventually.of_forall fun u => by
      dsimp only
      rw [(hz (p u)).2 μ,(hz (p u)).2 (μ-1)]
      rfl)

theorem bounded (f : C(K,ℝ)) : MemLp (fun u => f (p u)) ⊤ volume :=
  memLp_top_of_bound (f.continuous.comp p.continuous).aestronglyMeasurable ‖f‖
    (Eventually.of_forall fun u => f.norm_coe_le_norm (p u))

def coord (f : C(K,ℝ)) : Coef := (bounded p f).toLp _

theorem coord_ae (f : C(K,ℝ)) :
    ⇑(coord p f) =ᵐ[volume] fun u => f (p u) := (bounded p f).coeFn_toLp

def embed : C(K,ℝ) →L[ℝ] Coef := by
  let L : C(K,ℝ) →ₗ[ℝ] Coef := {
    toFun := coord p
    map_add' := by
      intro f g
      apply Lp.ext
      filter_upwards [coord_ae p (f+g),coord_ae p f,coord_ae p g,
        Lp.coeFn_add (coord p f) (coord p g)] with u he hf hg h
      rw [he,h,Pi.add_apply,hf,hg,ContinuousMap.add_apply]
    map_smul' := by
      intro c f
      apply Lp.ext
      filter_upwards [coord_ae p (c • f),coord_ae p f,Lp.coeFn_smul c (coord p f)] with u he hf h
      change coord p (c • f) u = (c • coord p f) u
      rw [he,h,Pi.smul_apply,hf,ContinuousMap.smul_apply] }
  apply L.mkContinuous 1
  intro f
  change ‖(bounded p f).toLp _‖ ≤ _
  rw [one_mul,Lp.norm_toLp,eLpNorm_exponent_top]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound
    (Eventually.of_forall fun u => f.norm_coe_le_norm (p u)))).trans_eq
    (ENNReal.toReal_ofReal (norm_nonneg _))

end Rotating.Incident
#print axioms Rotating.Incident.family
#print axioms Rotating.Incident.embed
