module

public import CriticalPoint.Geometry.FlatAtlasGerms
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! Continuation of Euclidean parametrizations across a connected chart overlap. -/

@[expose] public section
open Filter Metric Set
open scoped Topology
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M]
  {A : Set (OpenPartialHomeomorph M Plane)}

/-- In each flat chart containing its value, the parametrization has an affine
Euclidean expression near the given point. -/
def IsFlatParamAt (A : Set (OpenPartialHomeomorph M Plane)) (f : Plane → M) (x : Plane) : Prop :=
  ContinuousAt f x ∧ ∀ c ∈ A, f x ∈ c.source → ∃ (L : Plane ≃ₗᵢ[ℝ] Plane) (b : Plane),
    ∀ᶠ y in 𝓝 x, c (f y) = L y + b

/-- The germ of a flat parametrization at one point determines its values
throughout a connected set on which it remains locally flat. -/
theorem eqOn_of_flatParamAt [T2Space M] (hcover : ∀ m, ∃ c ∈ A, m ∈ c.source)
    {f g : Plane → M} {U : Set Plane} (hU : IsPreconnected U)
    (hf : ∀ x ∈ U, IsFlatParamAt A f x) (hg : ∀ x ∈ U, IsFlatParamAt A g x)
    (hinit : ∃ z ∈ U, f =ᶠ[𝓝 z] g) : EqOn f g U := by
  let S := {x | f =ᶠ[𝓝 x] g}
  suffices hclosed : closure S ∩ U ⊆ S by
    have hsub := hU.subset_of_closure_inter_subset isOpen_setOfPred_eventually_nhds hinit hclosed
    exact fun _ hx ↦ (show f =ᶠ[𝓝 _] g from hsub hx).eq_of_nhds
  rintro x ⟨hx, hxU⟩
  have hfreq : ∃ᶠ y in 𝓝 x, f =ᶠ[𝓝 y] g := mem_closure_iff_frequently.mp hx
  obtain ⟨hfc, hfa⟩ := hf x hxU
  obtain ⟨hgc, hga⟩ := hg x hxU
  have hfg : f x = g x := tendsto_nhds_unique_of_frequently_eq hfc hgc
    (hfreq.mono fun _ h ↦ h.eq_of_nhds)
  obtain ⟨c, hc, hfx⟩ := hcover (f x)
  have hgx : g x ∈ c.source := hfg ▸ hfx
  obtain ⟨L, b, hL⟩ := hfa c hc hfx
  obtain ⟨K, a, hK⟩ := hga c hc hgx
  obtain ⟨z, hz, hLz, hKz⟩ :=
    (hfreq.and_eventually (hL.eventually_nhds.and hK.eventually_nhds)).exists
  have he : (fun y ↦ L y + b) =ᶠ[𝓝 z] (fun y ↦ K y + a) := by
    filter_upwards [hLz, hKz, hz] with y h₁ h₂ he
    exact h₁.symm.trans ((congrArg c he).trans h₂)
  have hglobal : (fun y ↦ L y + b) = (fun y ↦ K y + a) :=
    AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℝ)
      (fun y _ ↦ (L.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt y).add analyticAt_const)
      (fun y _ ↦ (K.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt y).add analyticAt_const) he
  filter_upwards [hL, hK, hfc (c.open_source.mem_nhds hfx),
    hgc (c.open_source.mem_nhds hgx)] with y hy hy' hfy hgy
  exact c.injOn hfy hgy (hy.trans ((congrFun hglobal y).trans hy'.symm))

/-- A translated inverse chart has a flat parametrization at every point
whose coordinates belong to its chart target. -/
theorem FlatAtlasFrame.isFlatParamAt_translate (f : FlatAtlasFrame A) (hA : HasFlatTransitions A)
    (v x : Plane) (ht : f.axes (v + x) + f.chart f.center ∈ f.chart.target) :
    IsFlatParamAt A (fun y ↦ f.param (v + y)) x := by
  let P (y : Plane) := f.axes (v + y) + f.chart f.center
  have hP : Continuous P := by dsimp [P]; fun_prop
  have hF : ContinuousAt (fun y ↦ f.param (v + y)) x := by
    change ContinuousAt (f.chart.symm ∘ P) x
    exact ContinuousAt.comp (f := P) (f.chart.continuousAt_symm ht) hP.continuousAt
  refine ⟨hF, ?_⟩
  intro c hc hx
  obtain ⟨L, hL⟩ := hA f.chart f.mem_atlas c hc (f.param (v + x)) ⟨f.chart.map_target ht, hx⟩
  refine ⟨f.axes.trans L, c (f.param (v + x)) - L (f.axes x), ?_⟩
  filter_upwards [hF.tendsto.eventually hL, hP.continuousAt (f.chart.open_target.mem_nhds ht)]
    with y hy hyt
  change c (f.param (v + y)) = L (f.axes y) + _
  rw [hy, show f.chart (f.param (v + y)) = P y from f.chart.right_inv hyt,
    show f.chart (f.param (v + x)) = P x from f.chart.right_inv ht]
  simp only [P, map_add, map_sub]
  abel

end CriticalPoint
