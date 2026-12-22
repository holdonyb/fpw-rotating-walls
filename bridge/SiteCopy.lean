import SiteCompare
import SiteFields

noncomputable section
namespace Rotating.Shape
open MeasureTheory Set Filter Topology Metric FPW FPW.ModeBanach FPW.CenterParameters
open Energy Energy.Coordinates Energy.Dilation Energy.Meridian Shell Weak
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 60000
set_option synthInstance.maxSize 4096

namespace Site
variable {g : Space} (a : Site g)

namespace Family
variable {a} {n : ℕ} (f : a.Family n)
variable {q q' : Params} {k : a.Kernel}

theorem state_copy (h : f.Live (q,k)) (h' : f.Live (q',k))
    (eq : home q '' a.K = home q' '' a.K) {w : Wave 2}
    (st : a.localState n (q,k.1) (f.field (q,k)) w) :
    a.localState n (q',k.1) (f.field (q',k)) w := by
  have he : a.V q' = a.V q := by rw [V,V,eq]
  unfold localState at st ⊢
  change State (exponent n) k.1 a.b.c.rIn a.Ω (a.V q') (changeMap g q') a.b.δ
    (f.field (q',k)) w
  rw [he]
  have hi : changeMap g q' ⁻¹' a.V q ⊆ a.Ω := by rw [← he];exact a.inside q'
  refine ⟨hi,st.axis,st.off,st.smooth,st.equation,?_⟩
  have hc : ContDiff ℝ 1 (changeMap g q) := (a.small.change_diff h.1.valid).1
  have hd : ContDiff ℝ 1 (changeMap g q').symm := (a.small.change_diff h'.1.valid).2
  have ht := pull_ae (F := (changeMap g q).symm) hc st.energy
  filter_upwards [pull_ae hd ht,pull_ae hd (f.equal h h' eq)] with x hx hx' hv hk
  let y := (changeMap g q).symm (changeMap g q' x)
  have hy : changeMap g q y = changeMap g q' x := (changeMap g q).apply_symm_apply _
  have hz : a.b.δ y = -1 := by rw [← a.lift_fixed q y,hy,a.lift_fixed,hk]
  have hh := hx (hy.symm ▸ hv) hz
  change restrictValue a.Ω (f.field (q,k)) y = w (changeMap g q y) at hh
  rw [hy] at hh
  rw [(changeMap g q').symm_apply_apply] at hx'
  exact hx'.symm.trans hh

end Family
end Site
end Rotating.Shape
#print axioms Rotating.Shape.Site.Family.state_copy
