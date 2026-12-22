import WarpInstall
noncomputable section
namespace Rotating.Shape
open Set Filter Topology Metric FPW FPW.ModeBanach FPW.CenterParameters
open Energy Energy.Meridian Energy.PlaneTransfer Energy.ProfileCut
open scoped Real
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 76000
set_option synthInstance.maxSize 4096

namespace Layout
variable (l : Layout)

variable {g u : Space} {t : ℝ}

theorem proper {q : Params} (hq : Valid q) : Energy.Coordinates.ProperMove (home q) :=
  ⟨hq.spec.2.1,hq.spec.2.2,A,fun _ h => fixed q h⟩

def col (hg : Good g) (i : l.Index) : TraceReader.Coordinates (2*l.gap i) :=
  TraceReader.LogMap.column coords (proper hg.valid) (l.origin i) (l.rad_pos ha i) _

theorem col_P (hg : Good g) (i : l.Index) (x t : ℝ) :
    (l.col hg i).P (x,t) = place (center g) (l.ray i x t) := rfl

theorem col_change (hg : Good g) (q : Params) (i : l.Index) (x t : ℝ) :
    changeMap g q ((l.col hg i).P (x,t)) = place q (l.ray i x t) := by
  rw [col_P,place_eq,change_round,place_eq]

def speed (g : Space) (i : l.Index) :=
  TraceReader.LogMap.velocity coords (home (center g)) (l.origin i) (l.rad a i)

theorem collar (hg : Good g) (i : l.Index) :
    TraceReader.Coordinates.Collar (l.col hg i) (l.site hg).Ω (l.speed g i) := by
  apply TraceReader.LogMap.collar coords (proper hg.valid) _ _
    (mul_pos (by norm_num) (l.gap_pos i))
  intro θ h
  exact h.2 ⟨E (l.ray i 0 θ),⟨_,l.on_inner i θ,rfl⟩,rfl⟩

theorem ray_size (q : Params) (i : l.Index) {x : ℝ} (hx : x ≤ 2*l.gap i) (θ : ℝ) :
    ‖place q (l.ray i x θ)‖ ≤ l.stage.B :=
  place_le _ l.bound.le (l.shield (l.ray_le _ hx θ))

theorem col_into (hg : Good g) (q : Params) (i : l.Index) :
    ∀ x ∈ Ioc 0 (2*l.gap i), ∀ θ : ℝ,
      changeMap g q ((l.col hg i).P (x,θ)) ∈ (l.site hg).V q := by
  intro x hx θ
  rw [col_change,site_V,body_closed]
  refine ⟨mem_ball_zero_iff.mpr ((l.ray_size q i hx.2 θ).trans_lt ?_),?_⟩
  · unfold Stage.radius;linarith
  rintro ⟨y,hy,he⟩
  exact l.ray_clear i hx θ ((place q).injective he ▸ hy)

theorem col_cut (hg : Good g) (i : l.Index) :
    ∀ x ∈ Ioo 0 (2*l.gap i), ∀ θ : ℝ, l.stage.δ ((l.col hg i).P (x,θ)) = -1 := by
  intro x hx θ
  exact l.stage.signed_inside (l.ray_size (center g) i hx.2.le θ)

def surf (u : Space) (t : ℝ) : (i : l.Index) → Surface (l.gap i)
  | none => mainSurface u t
  | some j => ringSurface _ (ringCenter j) (microRadius l.M j)

theorem surf_eq (hq : Valid ((u,t),0)) (i : l.Index)
    {x : ℝ} (hx : x ∈ Icc 0 (2*l.gap i)) (θ : ℝ) :
    (l.surf u t i).P x θ = place ((u,t),0) (l.ray i x θ) := by
  cases i with
  | none =>
    rw [ray_central,place_eq,home_main hq hx];rfl
  | some j =>
    rw [l.across_fixed _ (l.ray_le (some j) hx.2 θ)]
    exact ring_point _ _ _ _ _

def tube (hg : Good g) (hq : Valid ((u,t),0)) (i : l.Index) :
    Tube (l.surf u t i) l.stage.c.rIn (l.site hg).Ω ((l.site hg).V ((u,t),0))
      (changeMap g ((u,t),0)) l.stage.δ where
  B := l.col hg i
  d := l.speed g i
  collar := l.collar hg i
  image x hx θ := (l.col_change hg _ _ _ _).trans (l.surf_eq hq i hx θ).symm
  into x hx θ := by
    rw [l.surf_eq hq i (Ioc_subset_Icc_self hx),← l.col_change hg]
    exact l.col_into hg _ i x hx θ
  near x hx θ := by
    rw [l.surf_eq hq i (Ioo_subset_Icc_self hx)]
    exact (l.ray_size _ i hx.2.le θ).trans_lt l.stage.inner_start
  cut := l.col_cut hg i

end Layout
end Rotating.Shape
#print axioms Rotating.Shape.Layout.tube
#print axioms Rotating.Shape.Layout.col_into
