import RingLayout
noncomputable section
namespace Rotating.Energy
open MeasureTheory Set Metric Filter Topology Weak Shell Dilation
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096

namespace Mask
variable {S Ω : Set Plane} [CompactSpace S]

def field (f : Lp ℂ 1 (area S)) (x : Plane) :=
  ∫ y : S, green 2 ‖x-y.val‖ * f y ∂area S

omit [CompactSpace S] in
theorem field_props (hs : IsCompact S) (f : Lp ℂ 1 (area S)) :
    (∀ j : ℕ, ContDiffOn ℝ j (field f) Sᶜ) ∧
    (∀ x ∈ Sᶜ, lap (field f) x + field f x = 0) ∧
    Rotating.outgoing 1 (field f) := by
  classical
  let g := fun x : Plane => if h : x ∈ S then f ⟨x,h⟩ else 0
  have he (x : S) : g x.val = f x := by simp [g,x.property]
  have hi : Integrable g (volume.restrict S) := by
    apply ((subplane hs).integrable_comp_emb (MeasurableEmbedding.subtype_coe hs.measurableSet)).mp
    rw [show g ∘ Subtype.val = ⇑f from funext he]
    exact L1.integrable_coeFn f
  have eq : field f = convolutionField (volume.restrict S) g (green 2) := by
    funext z
    unfold field convolutionField
    rw [← integral_subtype_comap hs.measurableSet]
    apply integral_congr_ae
    filter_upwards with y
    rw [he,mul_comm]
  rw [eq]
  obtain ⟨h1,h2⟩ := convolution_off_source (by decide : 2 ≤ 2) hs (ae_restrict_mem hs.measurableSet) hi
  obtain ⟨M,hM⟩ := hs.isBounded.subset_closedBall (0 : Plane)
  have ht : ∀ᵐ x ∂volume.restrict S, ‖x‖ ≤ max M 0 := by
    filter_upwards [ae_restrict_mem hs.measurableSet] with x hx
    exact (show ‖x‖ ≤ M by simpa using hM hx).trans (le_max_left _ _)
  exact ⟨h1,h2,(physical_tail (by decide : 2 ≤ 2) hi (le_max_right M 0) ht
    (u := convolutionField (volume.restrict S) g (green 2)) (R := 0) (fun _ _ => rfl)).1⟩

def evaluate {K : Set Plane} [CompactSpace K] (hd : Disjoint K S) :
    Lp ℂ 1 (area S) →L[ℝ] C(K,ℂ) :=
  let G : C(K × S,ℂ) := ⟨fun q => green 2 ‖q.1.val-q.2.val‖,
    green_cont (by decide) (by fun_prop) (fun q => norm_sub_pos_iff.mpr (fun he =>
      disjoint_left.mp hd q.1.property (he.symm ▸ q.2.property)))⟩
  transfer (pairing (area S)) G

end Mask

namespace ReturnRings
variable (b : ReturnRings) {Ω : Set Plane} {R : ℝ} {m p : Mask}

def density (Ω : Set Plane) (m : Mask) := comm (m.coef b.S) (outward Ω b.r)
def field (m : Mask) (u : H Ω) := Mask.field (b.density Ω m u)

theorem exterior_solution (u : H Ω) (m : Mask) :
    (∀ j : ℕ, ContDiffOn ℝ j (b.field m u) b.Sᶜ) ∧
    (∀ x ∈ b.Sᶜ, lap (b.field m u) x + b.field m u x = 0) ∧
    Rotating.outgoing 1 (b.field m u) :=
  Mask.field_props (compact_annulus _ _) _

theorem view_smooth {K : Set Plane} (hk : K ⊆ domain R) (h : b.Layout Ω R m p) (f : Smooth) (hf : tsupport f ⊆ Ω) :
    ∃ g : Smooth, ∃ hg : tsupport g ⊆ domain R,
      helm (domain R) (ofSmooth g hg) = b.rhs Ω (domain R) m p (ofSmooth f hf) ∧
      ∀ z : K, g z.val = p.a z.val • b.field m (ofSmooth f hf) z.val := by
  have ht := m.support_source (compact_annulus _ _).isClosed h.middle f
  have hc : HasCompactSupport (m.source f) :=
    HasCompactSupport.of_support_subset_isCompact (compact_annulus _ _)
      ((subset_tsupport _).trans ht)
  obtain ⟨w,hw⟩ := free_on_disk (m.source f) hc R
  have eq (x : b.next.Outer) : b.outgoing Ω m (ofSmooth f hf) x = w x.val :=
    (m.returned (compact_annulus _ _) h.middle f hf x.val).trans
      (hw x.val (h.outside x.property)).1.symm
  refine ⟨p.act w,p.acts_on (inter_subset_right.trans h.confined) w (subset_univ _),?_,?_⟩
  · apply ContinuousLinearMap.ext
    intro v
    have he := p.free_weak (m.source f) w h.confined (fun x hx => (hw x hx).2)
      (fun _ hx => h.cover (ht hx)) v
    rw [p.adjoint_load (compact_annulus _ _) h.exterior h.confined w _ eq,
      ← m.smooth_bracket (inter_subset_left.trans h.subset) h.outer f hf] at he
    exact he
  · intro z
    rw [p.act_apply,(hw z.val (hk z.property)).1]
    apply congrArg (fun t : ℂ => p.a z.val • t)
    exact (m.returned (compact_annulus _ _) h.middle f hf z.val).symm

theorem exterior_match {K : Set Plane} (hk : IsCompact K) (hsub : K ⊆ domain R)
    (sep : Disjoint K b.S) (hm : m.Flat K 1) (hp : EqOn p.a (fun _ => 1) K)
    (h : b.Layout Ω R m p)
    (L : H (domain R) ≃L[ℝ] Dual (H (domain R))) (hL : ∀ u, L u = helm (domain R) u)
    (u : H Ω) (he : ∀ v : H (domain R),
      helm Ω u (m.cut h.outer v) = collar Ω b.next (p.adj b.O) (m.coef b.S) u (m.cut h.outer v)) :
    ∀ᵐ x ∂volume.restrict K, restrictValue Ω u x = b.field m u x := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hk
  letI : IsFiniteMeasure (area K) := by
    constructor
    have e := (subplane hk).map_eq
    have hh := congrArg (fun μ : Measure Plane => μ univ) e
    simp only [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
      preimage_univ,Measure.restrict_apply_univ] at hh
    rw [hh]
    exact hk.measure_lt_top
  let V := domain R
  let F := b.rhs Ω V m p
  let T := (Mask.evaluate sep).comp (b.density Ω m)
  let Q := (read hk).comp (restrictValue V)
  let j := ContinuousMap.toLp (E := ℂ) 1 (area K) ℝ
  have hj' (f : C(K,ℂ)) : ⇑(j f) =ᵐ[area K] f := ContinuousMap.coeFn_toLp (area K) f
  have hh (a : H Ω) : Q (L.symm (F a)) = j (T a) := by
    refine graph_induction (p := fun a => Q (L.symm (F a)) = j (T a))
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_ a
    intro f hf
    obtain ⟨g,hg,eq,ht⟩ := b.view_smooth hsub h f hf
    change helm (domain R) _ = F _ at eq
    rw [← eq,← hL,L.symm_apply_apply]
    apply Lp.ext
    filter_upwards [take1_eq hk (value g),lift_ae hk (Mask.value_ae g),
      hj' (T (ofSmooth f hf))] with z h1 h2 h3
    have eqz := ht z
    rw [hp z.property,one_smul] at eqz
    exact h1.trans (h2.trans (eqz.trans h3.symm))
  let k : Ω ∩ tsupport m.a ⊆ V := inter_subset_left.trans h.subset
  have hd : L (m.cut k u) = F u := by
    rw [hL]
    apply ContinuousLinearMap.ext
    intro v
    rw [m.weak_product k h.outer,he,b.same_collar]
    change weakSource (p.adj b.O) (tests Ω (compact_annulus b.e b.f)) (b.outgoing Ω m u)
        (m.cut h.outer v) + m.bracket Ω V u v = m.bracket Ω V u v +
      weakSource (p.adj b.O) (tests V (compact_annulus b.e b.f)) (b.outgoing Ω m u) v
    rw [m.source_one h.outer (compact_annulus b.e b.f) h.one,add_comm]
  have hz := hh u
  rw [← hd,L.symm_apply_apply] at hz
  apply (ae_restrict_iff_subtype hk.measurableSet).mpr
  have heq := hj' (T u)
  rw [← hz] at heq
  filter_upwards [heq,take1_eq hk (restrictValue V (m.cut k u)),m.cut_region k hk hm u]
    with x h1 h2 h3
  rw [one_smul] at h3
  exact h3.1.symm.trans (h2.symm.trans h1)

end ReturnRings
end Rotating.Energy
#print axioms Rotating.Energy.ReturnRings.exterior_solution
#print axioms Rotating.Energy.ReturnRings.exterior_match
