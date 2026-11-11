module

public import CriticalPoint.Geometry.FlatGermAction

/-! Centered inverse charts in the construction of a Euclidean developing map. -/

@[expose] public section

open Filter Metric Set
open scoped Topology
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M]

/-- On a flat atlas, every change of centered coordinates is locally a linear isometry. -/
def HasFlatTransitions (A : Set (OpenPartialHomeomorph M Plane)) : Prop :=
  ∀ c ∈ A, ∀ d ∈ A, ∀ p ∈ c.source ∩ d.source, ∃ L : Plane ≃ₗᵢ[ℝ] Plane,
    ∀ᶠ x in 𝓝 p, d x = L (c x - c p) + d p

/-- A centered inverse chart, with a choice of Euclidean frame. -/
structure FlatAtlasFrame (A : Set (OpenPartialHomeomorph M Plane)) where
  chart : OpenPartialHomeomorph M Plane
  mem_atlas : chart ∈ A
  center : M
  mem_source : center ∈ chart.source
  axes : Plane ≃ₗᵢ[ℝ] Plane

variable {A : Set (OpenPartialHomeomorph M Plane)}

def FlatAtlasFrame.param (f : FlatAtlasFrame A) (y : Plane) : M :=
  f.chart.symm (f.axes y + f.chart f.center)

def flatAtlasGerms (A : Set (OpenPartialHomeomorph M Plane)) : Set (Germ (𝓝 (0 : Plane)) M) :=
  {s | ∃ f : FlatAtlasFrame A, Germ.ofFun f.param = s}

/-- Moving to any other flat chart at the same center preserves the germ
after a constant orthogonal change of the axes. -/
theorem FlatAtlasFrame.rechart (f : FlatAtlasFrame A) (hA : HasFlatTransitions A)
    (d : OpenPartialHomeomorph M Plane) (hd : d ∈ A) (hp : f.center ∈ d.source) :
    ∃ L : Plane ≃ₗᵢ[ℝ] Plane, f.param =ᶠ[𝓝 0] fun y ↦ d.symm (L y + d f.center) := by
  obtain ⟨R, hR⟩ := hA f.chart f.mem_atlas d hd f.center ⟨f.mem_source, hp⟩
  refine ⟨f.axes.trans R, ?_⟩
  have ht : Tendsto (fun y : Plane ↦ f.axes y + f.chart f.center) (𝓝 0)
      (𝓝 (f.chart f.center)) := by
    have hcont : Continuous (fun y : Plane ↦ f.axes y + f.chart f.center) := by fun_prop
    simpa only [map_zero, zero_add] using hcont.tendsto 0
  have hc : Tendsto f.param (𝓝 0) (𝓝 f.center) := by
    change Tendsto (fun y ↦ f.chart.symm (f.axes y + f.chart f.center)) _ _
    simpa only [Function.comp_def, FlatAtlasFrame.param, f.chart.left_inv f.mem_source] using
      (f.chart.continuousAt_symm (f.chart.map_source f.mem_source)).tendsto.comp ht
  filter_upwards [hc.eventually hR, hc.eventually (d.open_source.mem_nhds hp),
    ht.eventually (f.chart.open_target.mem_nhds (f.chart.map_source f.mem_source))]
    with y hy hyd hyc
  have hy' : f.chart (f.param y) = f.axes y + f.chart f.center := f.chart.right_inv hyc
  rw [hy', add_sub_cancel_right] at hy
  change f.param y = d.symm (R (f.axes y) + d f.center)
  rw [← hy, d.left_inv hyd]

/-- Each framed germ can be represented in a chart containing the prescribed
radius about its center. -/
theorem exists_uniform_flatAtlasFrame (hA : HasFlatTransitions A) {r : ℝ}
    (hcover : ∀ x, ∃ c ∈ A, x ∈ c.source ∧ ball (c x) r ⊆ c.target)
    (s : flatAtlasGerms A) :
    ∃ f : FlatAtlasFrame A, Germ.ofFun f.param = s.val ∧
      ball (f.chart f.center) r ⊆ f.chart.target := by
  obtain ⟨f, hf⟩ := s.property
  obtain ⟨d, hd, hx, hball⟩ := hcover f.center
  obtain ⟨L, hL⟩ := f.rechart hA d hd hx
  exact ⟨⟨d, hd, f.center, hx, L⟩, hL.symm.germ_eq.trans hf, hball⟩

/-- Translation of a centered chart representative is represented by the
same chart and frame, centered at the translated point. -/
theorem FlatAtlasFrame.translated_germ_mem (f : FlatAtlasFrame A) {r : ℝ}
    (hball : ball (f.chart f.center) r ⊆ f.chart.target)
    {v : Plane} (hv : ‖v‖ < r) :
    Germ.ofFun (fun y ↦ f.param (v + y)) ∈ flatAtlasGerms A := by
  have ht : f.axes v + f.chart f.center ∈ f.chart.target :=
    hball (by simpa [mem_ball, dist_eq_norm] using hv)
  let d : FlatAtlasFrame A := ⟨f.chart, f.mem_atlas, f.param v, f.chart.map_target ht, f.axes⟩
  refine ⟨d, congrArg Germ.ofFun (funext fun y ↦ ?_)⟩
  change f.chart.symm (f.axes y + f.chart (f.chart.symm _)) =
    f.chart.symm (f.axes (v + y) + f.chart f.center)
  rw [f.chart.right_inv ht, map_add]
  congr 1
  abel

end CriticalPoint
