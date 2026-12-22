import DiskObservation
import IncidentCut

noncomputable section
namespace Rotating.Energy
open Set MeasureTheory Filter Topology SchwartzMap Weak
open scoped RealInnerProductSpace ENNReal
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096

def partialR (i : Fin 2) (a : Plane → ℝ) (x : Plane) :=
  fderiv ℝ a x (EuclideanSpace.single i 1)

structure Mask where
  a : Plane → ℝ
  smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) a
  growth : a.HasTemperateGrowth
  bounded : MemLp a ∞ volume
  boundedD : ∀ i, MemLp (partialR i a) ∞ volume

namespace Mask
variable (m : Mask) {Ω V : Set Plane}

def A : Coef := m.bounded.toLp m.a
def D (i : Fin 2) : Coef := (m.boundedD i).toLp _
def act : Smooth →L[ℝ] Smooth := smulLeftCLM ℂ m.a

theorem act_apply (f : Smooth) (x : Plane) :
    m.act f x = m.a x • f x := smulLeftCLM_apply_apply m.growth f x

theorem act_slope (i : Fin 2) (f : Smooth) (x : Plane) :
    diff i (m.act f) x = m.a x • diff i f x + partialR i m.a x • f x := by
  have he : ⇑(m.act f) = m.a • (f : Plane → ℂ) := funext (m.act_apply f)
  rw [diff,diff,lineDerivOp_apply_eq_fderiv,lineDerivOp_apply_eq_fderiv,he,
    fderiv_smul (m.smooth.differentiable (by simp) x) f.differentiableAt]
  rfl

theorem mul_val (f : Square) :
    ⇑(multiply m.A f) =ᵐ[volume] fun x => m.a x • f x := by
  filter_upwards [multiply_ae m.A f,m.bounded.coeFn_toLp] with x h h'
  exact h.trans (congrArg (fun c : ℝ => c • f x) h')

theorem mul_slope (i : Fin 2) (f : Square) :
    ⇑(multiply (m.D i) f) =ᵐ[volume] fun x => partialR i m.a x • f x := by
  filter_upwards [multiply_ae (m.D i) f,(m.boundedD i).coeFn_toLp] with x h h'
  exact h.trans (congrArg (fun c : ℝ => c • f x) h')

def entry : Option (Fin 2) → Bundle →L[ℝ] Square
  | none => (multiply m.A).comp (slot none)
  | some i => (multiply m.A).comp (slot (some i)) + (multiply (m.D i)).comp (slot none)

def prod : Bundle →L[ℝ] Bundle := Incident.pack.comp (ContinuousLinearMap.pi m.entry)

theorem value_ae (f : Smooth) : ⇑(value f) =ᵐ[volume] f := f.coeFn_toLp 2 volume

theorem prod_graph (f : Smooth) : m.prod (graph f) = graph (m.act f) := by
  apply PiLp.ext
  rintro (_|i)
  · change multiply m.A (value f) = value (m.act f)
    apply Lp.ext
    filter_upwards [m.mul_val (value f),value_ae f,value_ae (m.act f)] with x h h1 h2
    rw [h,h1,h2,m.act_apply]
  · change multiply m.A (value (diff i f)) + multiply (m.D i) (value f) =
      value (diff i (m.act f))
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (multiply m.A (value (diff i f))) (multiply (m.D i) (value f)),
      m.mul_val (value (diff i f)),m.mul_slope i (value f),value_ae (diff i f),
      value_ae f,value_ae (diff i (m.act f))] with x h h1 h2 h3 h4 h5
    rw [h,Pi.add_apply,h1,h2,h3,h4,h5,m.act_slope]

theorem acts_on (h : Ω ∩ tsupport m.a ⊆ V) (f : Smooth) (hf : tsupport f ⊆ Ω) :
    tsupport (m.act f) ⊆ V :=
  (tsupport_smulLeftCLM_subset m.a f).trans ((inter_subset_inter hf Subset.rfl).trans h)

theorem prod_mem (h : Ω ∩ tsupport m.a ⊆ V) (u : H Ω) : m.prod u.val ∈ space V := by
  refine graph_induction (p := fun u : H Ω => m.prod u.val ∈ space V)
    ((denseGraph V).isClosed_topologicalClosure.preimage
      (m.prod.continuous.comp continuous_subtype_val)) ?_ u
  intro f hf
  change m.prod (graph f) ∈ space V
  rw [prod_graph]
  exact (ofSmooth _ (m.acts_on h f hf)).property

def cut (h : Ω ∩ tsupport m.a ⊆ V) : H Ω →L[ℝ] H V :=
  (m.prod.comp (space Ω).subtypeL).codRestrict (space V) (m.prod_mem h)

theorem cut_smooth (h : Ω ∩ tsupport m.a ⊆ V) (f : Smooth) (hf : tsupport f ⊆ Ω) :
    m.cut h (ofSmooth f hf) = ofSmooth (m.act f) (m.acts_on h f hf) :=
  Subtype.ext (m.prod_graph f)

theorem cut_val (h : Ω ∩ tsupport m.a ⊆ V) (u : H Ω) :
    restrictValue V (m.cut h u) = multiply m.A (restrictValue Ω u) := rfl

theorem cut_grad (h : Ω ∩ tsupport m.a ⊆ V) (u : H Ω) (i : Fin 2) :
    derivative V i (m.cut h u) = multiply m.A (derivative Ω i u) +
      multiply (m.D i) (restrictValue Ω u) := rfl

theorem symmetric (a : Coef) (u v : Square) :
    ⟪multiply a u,v⟫ = ⟪u,multiply a v⟫ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [multiply_ae a u,multiply_ae a v] with x hu hv
  rw [hu,hv,real_inner_smul_left,real_inner_smul_right]

def bracket (Ω V : Set Plane) : H Ω →L[ℝ] Dual (H V) :=
  ∑ i : Fin 2, ((((ip Square).flip.comp (derivative V i)).flip).comp
    ((multiply (m.D i)).comp (restrictValue Ω)) -
    (testValue V).comp ((multiply (m.D i)).comp (derivative Ω i)))

theorem bracket_apply (u : H Ω) (v : H V) :
    m.bracket Ω V u v =
    ∑ i : Fin 2, (⟪multiply (m.D i) (restrictValue Ω u), derivative V i v⟫ -
      ⟪multiply (m.D i) (derivative Ω i u),restrictValue V v⟫) := by
  simp only [bracket,sum_apply,sub_apply]
  rfl

theorem weak_product (h : Ω ∩ tsupport m.a ⊆ V) (k : V ∩ tsupport m.a ⊆ Ω)
    (u : H Ω) (v : H V) :
    helm V (m.cut h u) v = helm Ω u (m.cut k v) + m.bracket Ω V u v := by
  rw [helm_apply,helm_apply,bracket_apply]
  simp_rw [cut_grad,cut_val,inner_add_left,inner_add_right,symmetric,
    Finset.sum_add_distrib,Finset.sum_sub_distrib]
  abel

end Mask
end Rotating.Energy
#print axioms Rotating.Energy.Mask.weak_product
