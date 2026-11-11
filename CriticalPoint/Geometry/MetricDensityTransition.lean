module

public import CriticalPoint.Geometry.MetricDensity
public import CriticalPoint.Geometry.MetricComponentTransition
import Mathlib.Tactic.Ring

/-!
# Actual metric density on chart overlaps

On a genuine overlap, the actual chart densities satisfy
`metricDensity g p x = |det J| * metricDensity g q (ψ x)`, with exactly the
transition `ψ` and Euclidean derivative matrix `J` from the actual component
transition law. The point lies in the first chart target, and its inverse image
lies in the second chart source. Both overlap conditions are retained; no
outside-overlap identity, orientation, compactness, or Jacobian sign is assumed.

Take determinants of the proved actual congruence `Gp = J.transpose * Gq * J`.
Multiplicativity and transpose invariance give `det Gp = (det J)^2 * det Gq`.
Unfold the exposed actual density, distribute square root using nonnegativity
of the square, and use `sqrt((det J)^2) = |det J|`. The component law is a proved
theorem about the genuine chart derivative, not a transformation hypothesis.
Neither an alternate metric nor a determinant-positivity premise is introduced.

Source: standard coordinate transformation of Riemannian density. This is the
local compatibility required before gluing geometric volume; no global measure,
conformal scaling, or spectral conclusion is constructed or asserted here.
-/

public section

open Bundle Set
open scoped Manifold ContDiff Matrix

namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

/-- The actual density transforms by the absolute determinant of the actual chart derivative. -/
theorem metricDensity_transition (g : SmoothMetric M) (p q : M) {x : Plane}
    (hx : x ∈ (extChartAt model p).target)
    (hq : (extChartAt model p).symm x ∈ (extChartAt model q).source) :
    let ψ : Plane → Plane := (extChartAt model q) ∘ (extChartAt model p).symm
    let J : Matrix (Fin 2) (Fin 2) ℝ := LinearMap.toMatrix
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (fderiv ℝ ψ x).toLinearMap
    metricDensity g p x = |Matrix.det J| * metricDensity g q (ψ x) := by
  let ψ : Plane → Plane := (extChartAt model q) ∘ (extChartAt model p).symm
  let J : Matrix (Fin 2) (Fin 2) ℝ := LinearMap.toMatrix
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (fderiv ℝ ψ x).toLinearMap
  change metricDensity g p x = |Matrix.det J| * metricDensity g q (ψ x)
  have hM : Matrix.of (fun i j : Fin 2 ↦ metricComponent g p i j x) =
      J.transpose * Matrix.of (fun i j : Fin 2 ↦ metricComponent g q i j (ψ x)) * J :=
    metricComponent_transition g p q hx hq
  have hdet : Matrix.det (Matrix.of (fun i j : Fin 2 ↦ metricComponent g p i j x)) =
      Matrix.det J ^ 2 *
        Matrix.det (Matrix.of (fun i j : Fin 2 ↦ metricComponent g q i j (ψ x))) := by
    rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    ring
  change Real.sqrt (Matrix.det (Matrix.of (fun i j : Fin 2 ↦ metricComponent g p i j x))) =
    |Matrix.det J| *
      Real.sqrt (Matrix.det (Matrix.of (fun i j : Fin 2 ↦ metricComponent g q i j (ψ x))))
  rw [hdet, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

end CriticalPoint
