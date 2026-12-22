import DiskScale
import DiskFree
import MaskMeasure

noncomputable section
namespace Rotating.Energy
open Set MeasureTheory Metric Filter Topology Weak Shell Dilation
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096

/-- The commutator on the second ring can also source the artificial
outer collar. The cancellation is used only at zero inverse radius. -/
structure ReturnRings where
  r : Annuli
  e : ℝ
  f : ℝ
  gap : r.d < e
  last : e ≤ f

namespace ReturnRings
variable (b : ReturnRings)
def next : Annuli := ⟨b.r.c,b.r.d,b.e,b.f,b.r.second,b.gap,b.last⟩
abbrev I := annulus b.r.a b.r.b
abbrev S := annulus b.r.c b.r.d
abbrev O := annulus b.e b.f
instance : CompactSpace b.O := isCompact_iff_compactSpace.mp (compact_annulus _ _)

def incoming (Ω : Set Plane) (m : Mask) : H Ω →L[ℝ] C(b.r.Inner,ℂ) :=
  transfer ((pairing (area b.S)).comp (comm (m.coef b.S) (outward Ω b.r))) (flat b.r.bands)

def outgoing (Ω : Set Plane) (m : Mask) : H Ω →L[ℝ] C(b.next.Outer,ℂ) :=
  transfer ((pairing (area b.S)).comp (comm (m.coef b.S) (outward Ω b.r))) (flat (reversed b.next))

def extension (Ω V : Set Plane) (m p : Mask) : H Ω →L[ℝ] Dual (H V) :=
  (weakSource (p.adj b.O) (tests V (compact_annulus b.e b.f))).comp (b.outgoing Ω m)

def rhs (Ω V : Set Plane) (m p : Mask) : H Ω →L[ℝ] Dual (H V) :=
  m.bracket Ω V + b.extension Ω V m p

theorem same_collar (Ω : Set Plane) (m p : Mask) :
    collar Ω b.next (p.adj b.O) (m.coef b.S) = b.extension Ω Ω m p := rfl

variable {Ω : Set Plane} {R : ℝ} {m p : Mask}

structure Layout (Ω : Set Plane) (R : ℝ) (m p : Mask) : Prop where
  subset : Ω ⊆ domain R
  outer : domain R ∩ tsupport m.a ⊆ Ω
  inside : b.I ⊆ domain R
  outside : b.O ⊆ domain R
  confined : tsupport p.a ⊆ domain R
  middle : m.Away b.S
  exterior : p.Away b.O
  zero : m.Flat b.I 0
  one : m.Flat b.O 1
  cover : EqOn p.a (fun _ => 1) b.S
  core : EqOn p.a (fun _ => 1) b.I
  regular : b.I ⊆ closure (interior b.I)

theorem smooth_solution (h : b.Layout Ω R m p) (f : Smooth) (hf : tsupport f ⊆ Ω) :
    ∃ g : Smooth, ∃ hg : tsupport g ⊆ domain R,
      helm (domain R) (ofSmooth g hg) = b.rhs Ω (domain R) m p (ofSmooth f hf) ∧
      ∀ z : b.r.Inner, g z.val = b.incoming Ω m (ofSmooth f hf) z := by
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
    rw [p.act_apply,h.core z.property,one_smul,(hw z.val (h.inside z.property)).1]
    exact (m.returned (compact_annulus _ _) h.middle f hf z.val).symm

theorem measure_read (K : Set Plane) [CompactSpace K] (hk : IsCompact K)
    (reg : K ⊆ closure (interior K)) :
    ∃ j : C(K,ℂ) →L[ℝ] Lp ℂ 1 (area K), Function.Injective j ∧
      ∀ f : C(K,ℂ), ⇑(j f) =ᵐ[area K] f := by
  have ht : MeasurableEmbedding (Subtype.val : K → Plane) :=
    MeasurableEmbedding.subtype_coe hk.measurableSet
  have h (A : Set K) (ha : MeasurableSet A) :
      area K A = volume (Subtype.val '' A) :=
    Measure.comap_apply _ ht.injective (fun _ hs => ht.measurableSet_image.mpr hs) _ ha
  letI : IsFiniteMeasure (area K) := by
    constructor
    rw [h univ MeasurableSet.univ,image_univ,Subtype.range_coe]
    exact hk.measure_lt_top
  letI : (area K).IsOpenPosMeasure := by
    constructor
    intro U hu hne
    rw [h U hu.measurableSet]
    obtain ⟨V,hv,rfl⟩ := isOpen_induced_iff.mp hu
    obtain ⟨x,hx⟩ := hne
    have hn : (V ∩ interior K).Nonempty :=
      (_root_.mem_closure_iff.mp (reg x.property)) V hv hx
    refine ne_of_gt ((hv.inter isOpen_interior).measure_pos volume hn |>.trans_le (measure_mono ?_))
    intro y hy
    exact ⟨⟨y,interior_subset hy.2⟩,hy.1,rfl⟩
  exact ⟨ContinuousMap.toLp 1 (area K) ℝ, ContinuousMap.toLp_injective (area K),fun f => ContinuousMap.coeFn_toLp (area K) f⟩

theorem zero_return (h : b.Layout Ω R m p)
    (L : H (domain R) ≃L[ℝ] Dual (H (domain R))) (hL : ∀ u, L u = helm (domain R) u)
    (u : H Ω) (he : ∀ v : H (domain R),
      helm Ω u (m.cut h.outer v) = collar Ω b.next (p.adj b.O) (m.coef b.S) u (m.cut h.outer v)) :
    ∀ x : b.r.Inner, (∫ y, green 2 ‖x.val-y.val‖ *
      comm (m.coef b.S) (outward Ω b.r) u y ∂area b.S) = 0 := by
  let V := domain R
  let F := b.rhs Ω V m p
  let T := b.incoming Ω m
  let hk := compact_annulus b.r.a b.r.b
  let Q := (read hk).comp (restrictValue V)
  obtain ⟨j,hj,hj'⟩ := measure_read b.I hk h.regular
  have hh (a : H Ω) : Q (L.symm (F a)) = j (T a) := by
    refine graph_induction (p := fun a => Q (L.symm (F a)) = j (T a))
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_ a
    intro f hf
    obtain ⟨g,hg,eq,ht⟩ := b.smooth_solution h f hf
    change helm (domain R) _ = F _ at eq
    rw [← eq,← hL,L.symm_apply_apply]
    apply Lp.ext
    filter_upwards [take1_eq hk (value g),lift_ae hk (Mask.value_ae g),
      hj' (T (ofSmooth f hf))] with z h1 h2 h3
    exact h1.trans (h2.trans ((ht z).trans h3.symm))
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
  have hj0 : j (T u) = j 0 := hz.symm.trans ((m.read_zero k hk h.zero u).trans (map_zero j).symm)
  intro x
  exact DFunLike.congr_fun (hj hj0) x

end ReturnRings
end Rotating.Energy
#print axioms Rotating.Energy.ReturnRings.smooth_solution
#print axioms Rotating.Energy.ReturnRings.zero_return
