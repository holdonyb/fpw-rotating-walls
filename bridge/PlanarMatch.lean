import PlanarSlope

noncomputable section
namespace Rotating.PlanarLift.Device
open FPW FPW.ModeBanach FPW.CenterParameters FPW.StripPacked
open Filter Topology Metric Solid Set

variable (e : Device) {j K : ℕ} {hj : 1 ≤ j} {h : 0 < e.w.L}

theorem projected (hs' : j+1 = e.w.s) (a : Space) (u : RegularInput.V)
    (v : Circle.Chart h hj K) (he : v.U = e.w.U (a,u)) :
    observe h hj K d (v.C,v.low,v.Z) = e.w.Φ (a,u) := by
  have hm : v.column.u = e.w.u (a,u) := by
    change Circle.mode v.U = _
    rw [he]
    rfl
  obtain ⟨hb,hr⟩ := v.column.band
  rw [hm,hs'] at hb
  have eq : e.w.packed h (a,u) = v.column.packed := by
    rw [WallProblem.packed,dif_pos hb]
    apply raw_ext e.w.s
    intro n t ht
    rw [raw_pack _ _ _ ht,← hs',hr n ht,hm]
  change WallProjection.traceMap h (j+1) d v.column.packed =
    WallProjection.traceMap h e.w.s d (e.w.packed h (a,u))
  rw [hs',eq]

theorem slope (hcy : e.w.Cylinder (e.g,e.v)) (v : Circle.Chart h hj K)
    (he : v.U = e.w.U (e.g,e.v)) :
    Circle.mean 1 (v.Ux e.w.L) = e.w.du (e.g,e.v) 1 e.w.L := by
  have hi : e.w.L ∈ Ioo 0 (2*e.w.L) := ⟨h,by linarith⟩
  have eq : v.Ux e.w.L = e.w.Ux (e.g,e.v) e.w.L := by
    funext t
    have h1 := v.cylinder.deriv_x _ hi t
    rw [he] at h1
    exact h1.unique (hcy.deriv_x _ hi t)
  rw [eq]
  rfl

/-- The normalized planar field is matched on the reference cylinder.
No derivative, slope or smallness bound is part of this interface. -/
def Matched {n : ℕ} (hn : 3 ≤ n+1) : Prop :=
  ∃ (r : Shell.Annuli) (s K : ℕ) (hL : 0 < e.w.L) (h₁ : 1 ≤ s)
    (q : Space × r.Turn → Inputs e.w.L)
    (p : ℝ → Space → ℝ → Circle.Chart hL h₁ K),
    s+1 = e.w.s ∧ AnalyticAt ℝ q (e.g,0,r.base) ∧
    (∀ᶠ a in 𝓝 e.g, ∀ u ∈ ball e.w.v₀ e.w.vRadius, e.linked a u →
      ∃ v : Circle.Chart hL h₁ K, v.U = e.w.U (a,u) ∧ q (a,0,r.base) = (v.C,v.low,v.Z)) ∧
    (∀ᶠ z : ℝ × Space in atTop ×ˢ 𝓝 e.g, ∀ᶠ t in 𝓝 (0:ℝ),
      let w := p z.1 z.2 t;
      q (rotate t z.2,t,r.physical hn z.1) = (w.C,w.low,w.Z) ∧
      ∀ θ, w.U e.w.L θ = (p z.1 z.2 0).U e.w.L (θ-t)) ∧
    ∀ᶠ z : ℝ × Space in atTop ×ˢ 𝓝 e.g, Realizes hn z.1 z.2 (p z.1 z.2 0)

set_option maxHeartbeats 1400000 in
theorem attached_of_match {n : ℕ} {hn : 3 ≤ n+1} (hr : e.Ready)
    (hd : (e.w.du (e.g,e.v) 1 e.w.L).re ≠ 0) (hcy : e.w.Cylinder (e.g,e.v))
    (hm : e.Matched hn) : e.Attached hn := by
  obtain ⟨_,_,_,_,_,_,_,_,hv,_,_,he,_⟩ := hr
  obtain ⟨r,s,K,hL,h₁,q,p,hs',ha,hbase,ht,hp⟩ := hm
  obtain ⟨v,hv',hq⟩ := hbase.self_of_nhds e.v hv he
  refine ⟨r,s,K,hL,h₁,d,v,q,p,hs',d_ne,by rwa [e.slope hcy v hv'],ha,hq,?_,ht,hp⟩
  filter_upwards [hbase] with a h'
  intro u hu hu'
  obtain ⟨v',he',hq'⟩ := h' u hu hu'
  rw [hq']
  exact e.projected hs' a u v' he'

theorem common_device : ∃ e : Device, e.Ready ∧
    (e.w.du (e.g,e.v) 1 e.w.L).re ≠ 0 ∧
    ((∀ n : ℕ, ∀ hn : 3 ≤ n+1, e.Matched hn) → answer) := by
  obtain ⟨a,hr,hd,hcy⟩ := exists_transverse
  exact ⟨a,hr,hd,fun hm => a.conditional_answer hr
    (fun n hn => a.attached_of_match hr hd hcy (hm n hn))⟩

end Rotating.PlanarLift.Device
#print axioms Rotating.PlanarLift.Device.common_device
