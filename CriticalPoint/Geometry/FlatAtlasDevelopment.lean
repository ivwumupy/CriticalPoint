module

public import CriticalPoint.Geometry.FlatChartContinuation
public import CriticalPoint.Geometry.GlobalFlatAction
public import CriticalPoint.Geometry.DevelopedCover
public import CriticalPoint.Geometry.UniformFlatRadius

/-! The Euclidean development of a surface admitting flat disks of uniform radius. -/

public section
open Filter Metric Set Function
open scoped Topology
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
  {A : Set (OpenPartialHomeomorph M Plane)}

/-- Continue a chosen framed chart in all Euclidean directions. Compact
surfaces have the required uniform disk radius in every flat atlas. -/
theorem exists_cover_of_uniform_flat_atlas (hA : HasFlatTransitions A) {r : ℝ} (hr : 0 < r)
    (hcover : ∀ x, ∃ c ∈ A, x ∈ c.source ∧ ball (c x) r ⊆ c.target) :
    ∃ p : Plane → M, Surjective p ∧ IsCoveringMap p ∧ DevelopsEuclideanDisks A r p := by
  classical
  let S := flatAtlasGerms A
  have hc (x : M) : ∃ c ∈ A, x ∈ c.source := by
    obtain ⟨c, h, h', _⟩ := hcover x
    exact ⟨c, h, h'⟩
  choose F hF hball using exists_uniform_flatAtlasFrame hA hcover
  have hflat (s : S) (v x : Plane) (h : v + x ∈ ball 0 r) :
      IsFlatParamAt A (fun y ↦ (F s).param (v + y)) x :=
    (F s).isFlatParamAt_translate hA v x (hball s (by
      simpa only [mem_ball, dist_eq_norm, add_sub_cancel_right, sub_zero,
        LinearIsometryEquiv.norm_map] using h))
  obtain ⟨act, hact, hzero, hadd⟩ := exists_local_translation_of_germs S
    (fun s ↦ (F s).param) hF hr
    (fun s _ hv ↦ (F s).translated_germ_mem (hball s) hv) (by
      intro s t v U _ hU h1 h2 hinit
      apply eqOn_of_flatParamAt hc hU _ (fun x hx ↦ hflat s v x (h2 x hx)) hinit
      intro x hx
      simpa using hflat t 0 x (by simpa using h1 hx))
  obtain ⟨T, hsmall, _, hsum⟩ := exists_global_translation_action hr act (funext hzero)
    (fun u v hu hv huv ↦ funext fun s ↦ hadd u v s hu hv huv)
  let m : M := Classical.choice inferInstance
  obtain ⟨c₀, hc₀, hm⟩ := hc m
  let f₀ : FlatAtlasFrame A := ⟨c₀, hc₀, m, hm, .refl ℝ Plane⟩
  let s₀ : S := ⟨_, f₀, rfl⟩
  let p (z : Plane) := (F (T z s₀)).param 0
  have hp (z u : Plane) (hu : ‖u‖ < r) : p (z + u) = (F (T z s₀)).param u := by
    have hg := (hF (act u (T z s₀))).trans (hact u (T z s₀) hu)
    have h := (Germ.coe_eq.mp hg).eq_of_nhds
    simpa only [p, add_comm z u, hsum u z, comp_apply, hsmall u hu, add_zero] using h
  have hdev : DevelopsEuclideanDisks A r p := by
    intro c hca z hz s hs hsr hcball
    let f := F (T z s₀)
    have hcenter : p z = f.center := by
      change f.chart.symm (f.axes 0 + f.chart f.center) = f.center
      simp [f.chart.left_inv f.mem_source]
    obtain ⟨L, hL⟩ := f.rechart hA c hca (hcenter ▸ hz)
    let d : FlatAtlasFrame A := ⟨c, hca, p z, hz, L⟩
    have hinit : f.param =ᶠ[𝓝 0] d.param := by
      change f.param =ᶠ[𝓝 0] fun y ↦ c.symm (L y + c (p z))
      rwa [hcenter]
    have hboth : EqOn f.param d.param (ball 0 s) := by
      apply eqOn_of_flatParamAt hc (convex_ball (0 : Plane) s).isPreconnected
      · intro x hx
        simpa [f] using hflat (T z s₀) 0 x (by simpa using ball_subset_ball hsr hx)
      · intro x hx
        have ht : d.axes (0 + x) + d.chart d.center ∈ d.chart.target := by
          apply hcball
          simpa [d, mem_ball, dist_eq_norm] using hx
        simpa using d.isFlatParamAt_translate hA 0 x ht
      · exact ⟨0, mem_ball_self hs, hinit⟩
    refine ⟨L, fun u hu ↦ ?_⟩
    rw [hp z u ((show ‖u‖ < s by simpa using hu).trans_le hsr), hboth hu]
    simp [d, FlatAtlasFrame.param, add_comm]
  obtain ⟨hs, hcov⟩ := covering_of_developsEuclideanDisks A hc hr p hdev
  exact ⟨p, hs, hcov, hdev⟩

/-- A connected compact surface with Euclidean chart changes is covered by
the Euclidean plane through a map which develops every sufficiently small disk. -/
theorem exists_cover_of_compact_flat_atlas [CompactSpace M] (hA : HasFlatTransitions A)
    (hcover : ∀ x, ∃ c ∈ A, x ∈ c.source) :
    ∃ (r : ℝ) (p : Plane → M), 0 < r ∧ Surjective p ∧ IsCoveringMap p ∧
      DevelopsEuclideanDisks A r p := by
  obtain ⟨r, hr, h⟩ := exists_uniform_chart_radius (fun c : A ↦ c.val)
    (fun x ↦ (show ∃ c : A, x ∈ c.val.source by
      obtain ⟨c, hc, hx⟩ := hcover x
      exact ⟨⟨c, hc⟩, hx⟩))
  obtain ⟨p, hs, hcov, hd⟩ := exists_cover_of_uniform_flat_atlas hA hr (fun x ↦ by
    obtain ⟨c, hx, hb⟩ := h x
    exact ⟨c, c.property, hx, ball_subset_closedBall.trans hb⟩)
  exact ⟨r, p, hr, hs, hcov, hd⟩

end CriticalPoint
