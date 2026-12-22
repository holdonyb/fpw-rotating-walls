import FlatUnique
import FPW.Difference

noncomputable section
namespace Rotating.Energy.PlaneTransfer
open MeasureTheory Set Filter Topology Metric FPW
open scoped Real
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096

variable {D : Set ℂ} {s t F : Field} {c : ℝ}

/-- Uniqueness relative to a known planar solution, even when the
parameter is not on an analytic rotation orbit. -/
theorem compare (hD : IsOpen D) (hcon : IsPreconnected (exterior D))
    (hc : 0 < c) (hout : ∀ z, c ≤ ‖z‖ → z ∈ exterior D)
    (hpde : Helmholtz 1 (FPW.total 1 1 s) (exterior D))
    (htr : ContinuousOn (FPW.total 1 1 s) Dᶜ)
    (hw : ∀ z ∈ frontier D, FPW.total 1 1 s z = 0)
    (ho : Sommerfeld 1 s) (ht : Solution 1 1 D t F) :
    EqOn (FPW.total 1 1 s) (FPW.total 1 1 t) Dᶜ := by
  classical
  let u := Flow.difference D s t
  have hz (x : ℂ) (hx : x ∈ frontier D) : (s - t) x = 0 := by
    have h := hw x hx
    have j := ht.wall x hx
    rw [FPW.total] at h j
    exact sub_eq_zero.mpr (add_left_cancel (h.trans j.symm))
  have off (x : ℂ) (hx : x ∉ exterior D) : u x = 0 := by
    by_cases h : x ∈ D
    · simp [u,Flow.difference,h]
    have hf : x ∈ frontier D := hD.frontier_eq.symm ▸
      (show x ∈ closure D \ D from ⟨not_not.mp hx,h⟩)
    have hx' : x ∈ Dᶜ := h
    simp only [u,Flow.difference,Set.piecewise,hx',if_true,hz _ hf]
  have hu : Continuous u := by
    have h : ContinuousOn (s - t) Dᶜ := by
      refine (htr.sub ht.trace).congr fun x _ => ?_
      simp only [FPW.total,Pi.sub_apply]
      abel
    unfold u Flow.difference
    apply continuousOn_univ.mp
    refine ContinuousOn.piecewise ?_ ?_ continuousOn_const
    · intro x hx
      exact hz x (by simpa only [frontier_compl] using hx.2)
    · simpa only [univ_inter,hD.isClosed_compl.closure_eq] using h
  have he : Helmholtz 1 u (exterior D) := by
    refine (hpde.sub ht.pde (exterior_open D)).congr (exterior_open D) fun x hx => ?_
    rw [show u x = (s-t) x from Flow.diff_eqOn D s t hx,Pi.sub_apply]
    simp only [FPW.total,add_sub_add_left_eq_sub]
  have hr : Sommerfeld 1 u := by
    have sm {z : Field} (h : Helmholtz 1 (FPW.total 1 1 z) (exterior D))
        {x : ℂ} (hx : x ∈ exterior D) : DifferentiableAt ℝ z x := by
      have h1 := (h.1.contDiffAt ((exterior_open D).mem_nhds hx)).differentiableAt (by norm_num)
      have h2 := h1.sub ((contDiff_planeWave (n := 1) 1 1).differentiable (by norm_num) x)
      exact h2.congr_of_eventuallyEq (Eventually.of_forall fun z => by simp [FPW.total])
    have h : Sommerfeld 1 (s - t) := by
      have hh := ho.add (ht.outgoing.smul (-1))
        ⟨c,fun x hx => ⟨sm hpde (hout x hx),(sm ht.pde (hout x hx)).const_smul (-1:ℂ)⟩⟩
      simpa only [neg_one_smul,sub_eq_add_neg] using hh
    intro ε hε
    obtain ⟨R,hR,h'⟩ := h ε hε
    refine ⟨max R c,hR.trans_le (le_max_left _ _),fun r hr e hnorm => ?_⟩
    have h₀ := (le_max_left _ _).trans hr
    have hx : (r:ℂ) * e ∈ exterior D := hout _ (by
      rw [norm_mul,hnorm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hR.trans_le h₀)]
      exact (le_max_right _ _).trans hr)
    have heq : u =ᶠ[𝓝 ((r:ℂ)*e)] s-t :=
      (Flow.diff_eqOn D s t).eventuallyEq_of_mem ((exterior_open D).mem_nhds hx)
    rw [heq.fderiv_eq,heq.eq_of_nhds]
    exact h' r h₀ e hnorm
  have zero := dirichlet hc.le (exterior_open D) hcon (fun z h => hout z h.le) hu off he hr
  intro z hz'
  have h : u z = 0 := by
    by_cases h : z ∈ exterior D
    · exact zero _ h
    exact off _ h
  rw [show u z = (s-t) z by simp only [u,Flow.difference,Set.piecewise,hz',if_true],Pi.sub_apply,sub_eq_zero] at h
  simp [FPW.total,h]

end Rotating.Energy.PlaneTransfer
#print axioms Rotating.Energy.PlaneTransfer.compare
