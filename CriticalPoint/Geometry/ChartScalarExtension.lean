module

public import CriticalPoint.Geometry.Surface
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Topology.Algebra.Support

/-!
# Compactly supported scalar extension through an actual chart

`chartScalarExtension p φ` is literally `φ` composed with the extended chart
on its true source and zero elsewhere. A globally smooth Euclidean scalar
whose closed support is compact and contained in the true chart target gives
a globally smooth, compactly supported manifold scalar. Its closed support
stays inside the chart source, not merely pointwise zero outside that source.
The surface is Hausdorff; no metric, compactness of the whole manifold,
measurable structure, or supplied extension regularity is assumed.

The inverse-chart image of the compact Euclidean support is compact by the
actual inverse chart's continuity on its target. Hausdorffness makes this
image closed. Outside it the extension is genuinely zero on an open
neighborhood. On the chart source the extension agrees on an open
neighborhood with the smooth chart composition. These two local arguments
prove global smoothness without assuming smoothness of either chart beyond
its domain, global chart injectivity, or eventual C∞ from C∞ at a point.

Source role: chart-supported smooth scalar perturbations and conformal tests
in the Gu–Yau surface argument. Jet realization, metric-jet continuity,
density, openness, and genericity are separate results, not asserted here.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]

/-- Compose a scalar with the actual chart on its source and extend by zero. -/
def chartScalarExtension (p : M) (φ : Plane → ℝ) : M → ℝ :=
  (extChartAt model p).source.indicator (φ ∘ extChartAt model p)

variable [IsManifold model ∞ M] [T2Space M]

/-- Smooth compact Euclidean support inside the chart target gives a globally
smooth compact extension whose closed support stays in the chart source. -/
theorem contMDiff_hasCompactSupport_chartScalarExtension (p : M) (φ : Plane → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hcompact : HasCompactSupport φ)
    (htarget : tsupport φ ⊆ (extChartAt model p).target) :
    ContMDiff model 𝓘(ℝ, ℝ) ∞ (chartScalarExtension p φ) ∧
      HasCompactSupport (chartScalarExtension p φ) ∧
        tsupport (chartScalarExtension p φ) ⊆ (extChartAt model p).source := by
  let e := extChartAt model p
  let K : Set M := e.symm '' tsupport φ
  have hK : IsCompact K :=
    hcompact.image_of_continuousOn ((continuousOn_extChartAt_symm p).mono htarget)
  have hKsource : K ⊆ e.source := by
    rintro x ⟨z, hz, rfl⟩
    exact e.map_target (htarget hz)
  have hzero (x : M) (hx : x ∉ K) : chartScalarExtension p φ x = 0 := by
    by_cases hs : x ∈ e.source
    · have hz : φ (e x) = 0 := by
        by_contra hn
        exact hx ⟨e x, subset_tsupport φ hn, e.left_inv hs⟩
      change e.source.indicator (φ ∘ e) x = 0
      rw [indicator_of_mem hs]
      exact hz
    · exact indicator_of_notMem hs _
  have hsupport : tsupport (chartScalarExtension p φ) ⊆ K :=
    closure_minimal (Function.support_subset_iff'.mpr hzero) hK.isClosed
  refine ⟨?_, HasCompactSupport.intro hK hzero, hsupport.trans hKsource⟩
  intro x
  by_cases hx : x ∈ e.source
  · have hchart : ContMDiffAt model model ∞ e x :=
      contMDiffAt_extChartAt' (by simpa only [e, extChartAt_source] using hx)
    have heq : chartScalarExtension p φ =ᶠ[𝓝 x] φ ∘ e := by
      filter_upwards [(isOpen_extChartAt_source (I := model) p).mem_nhds hx] with y hy
      exact indicator_of_mem hy _
    exact (hφ.contMDiff.contMDiffAt.comp x hchart).congr_of_eventuallyEq heq
  · have hxK : x ∉ K := fun h ↦ hx (hKsource h)
    have heq : chartScalarExtension p φ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxK] with y hy
      exact hzero y hy
    exact contMDiffAt_const.congr_of_eventuallyEq heq

end CriticalPoint
