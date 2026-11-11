module

public import CriticalPoint.Geometry.MetricTopology
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Positive definiteness of the actual coordinate metric matrix

For a smooth metric `g` and a point `x` in the target of the chart at `p`, the
literal matrix `fun i j ↦ metricComponent g p i j x` is positive definite.
No positivity premise on a replacement coordinate matrix is used. The chart
membership is essential: the inverse-chart derivative is invertible there,
and no positivity of the globally defined components outside the chart target
is claimed. Compactness and orientation of the surface are not required.

The full-plane model has range `univ`, so Mathlib's invertibility theorem for
the inverse-chart derivative within the model range applies to the ambient
derivative used by `metricComponent`. Compose it with the canonical
`NormedSpace.fromTangentSpace` inverse. This injective linear map carries the
Euclidean coordinate basis to independent tangent vectors. After installing
exactly `g`'s Riemannian bundle locally, their Gram matrix is definitionally
the actual component matrix; the standard Gram criterion gives positivity.
No additional metric or global instance is introduced.

Source: standard coordinate Riemannian geometry. This supplies the lowest
positivity prerequisite toward geometric chart densities and Riemannian volume,
needed before a genuine Sobolev/L2 realization for the growth and genericity
arguments. Determinant densities, their transformation and gluing, conformal
scaling, and spectral conclusions are separate results and are not asserted here.
-/

public section

open Bundle Set
open scoped Manifold ContDiff

namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

/-- The actual coordinate matrix of a smooth metric is positive definite on its chart target. -/
theorem metricComponent_posDef (g : SmoothMetric M) (p : M) {x : Plane}
    (hx : x ∈ (extChartAt model p).target) :
    Matrix.PosDef (fun i j : Fin 2 ↦ metricComponent g p i j x) := by
  let metricComponentPosDefMetricG :
      RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hD : (mfderiv model model (extChartAt model p).symm x).IsInvertible := by
    simpa [model] using
      (isInvertible_mfderivWithin_extChartAt_symm (I := model) hx)
  let L : Plane →ₗ[ℝ] TangentSpace model ((extChartAt model p).symm x) :=
    (mfderiv model model (extChartAt model p).symm x).toLinearMap.comp
      (NormedSpace.fromTangentSpace x).symm.toLinearMap
  have hL : Function.Injective L :=
    hD.bijective.1.comp (NormedSpace.fromTangentSpace x).symm.injective
  change Matrix.PosDef (Matrix.gram ℝ (fun i : Fin 2 ↦ L (EuclideanSpace.single i 1)))
  apply Matrix.posDef_gram_of_linearIndependent
  have hB : LinearIndependent ℝ (EuclideanSpace.basisFun (Fin 2) ℝ) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.linearIndependent
  have hMap := hB.map' L (LinearMap.ker_eq_bot.mpr hL)
  simpa only [Function.comp_def, EuclideanSpace.basisFun_apply] using hMap

end CriticalPoint
