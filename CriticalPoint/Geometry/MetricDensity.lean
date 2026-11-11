module

public import CriticalPoint.Geometry.MetricComponentPosDef
import CriticalPoint.Geometry.MetricComponentSmoothness
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Positive smooth actual chart metric density

The scalar `metricDensity g p x` is the square root of the determinant of the
actual coordinate metric matrix at `x` in the chart at `p`. `Matrix.of` is only
the canonical constructor for that literal component matrix. The density is
strictly positive and C-infinity on the chart target; no positivity or smoothness
outside that target, compactness, or orientation of the surface is asserted.

Positive definiteness of the actual component matrix gives a strictly positive
determinant. Each actual component is smooth, so the two-by-two determinant
polynomial is smooth. Square root is smooth away from zero, and the established
positivity supplies precisely that nonvanishing condition on the chart target.
Neither matrix positivity nor component smoothness is an extra hypothesis.

Source: the standard coordinate formula for Riemannian volume density. This
provides genuine positive smooth local density data needed before geometric
volume and a Sobolev/L2 realization in the growth and genericity arguments.
Chart transition, gluing into a global measure, and conformal density scaling
are separate results and are not claimed here.
-/

public section

open Bundle Set
open scoped Manifold ContDiff

namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

/-- The actual scalar coordinate density, without any claim outside the chart target. -/
@[expose] noncomputable def metricDensity (g : SmoothMetric M) (p : M) (x : Plane) : ℝ :=
  Real.sqrt (Matrix.det (Matrix.of (fun i j : Fin 2 ↦ metricComponent g p i j x)))

/-- The actual chart metric density is strictly positive and smooth on the chart target. -/
theorem metricDensity_pos_and_contDiffOn (g : SmoothMetric M) (p : M) :
    (∀ x ∈ (extChartAt model p).target, 0 < metricDensity g p x) ∧
      ContDiffOn ℝ ∞ (metricDensity g p) (extChartAt model p).target := by
  have hpos : ∀ x ∈ (extChartAt model p).target,
      0 < Matrix.det (Matrix.of (fun i j : Fin 2 ↦ metricComponent g p i j x)) :=
    fun _ hx ↦ (metricComponent_posDef g p hx).det_pos
  have hdet : ContDiffOn ℝ ∞
      (fun x ↦ Matrix.det (Matrix.of (fun i j : Fin 2 ↦ metricComponent g p i j x)))
      (extChartAt model p).target := by
    simp only [Matrix.det_fin_two]
    exact ((metricComponent_contDiffOn g p 0 0).mul (metricComponent_contDiffOn g p 1 1)).sub
      ((metricComponent_contDiffOn g p 0 1).mul (metricComponent_contDiffOn g p 1 0))
  refine ⟨fun x hx ↦ Real.sqrt_pos.mpr (hpos x hx), ?_⟩
  exact hdet.sqrt (fun x hx ↦ (hpos x hx).ne')

end CriticalPoint
