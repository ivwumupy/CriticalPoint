module

public import CriticalPoint.Geometry.MetricDensity
public import CriticalPoint.Geometry.ConformalMetric

/-!
# Conformal scaling of the actual chart metric density

Scaling an actual smooth surface metric by a positive smooth factor `ρ` scales
its actual chart density by `ρ` evaluated at the inverse-chart point. The result
holds at every coordinate, not just the chart target: the same inverse-chart
derivative occurs on both sides, even where no geometric chart interpretation
or positivity of the original density is asserted.

Each metric component is the given metric inner product on two inverse-chart
derivatives. The actual conformal metric therefore multiplies the literal
component matrix by `ρ`. Its two-dimensional determinant is multiplied by
`ρ²`; multiplicativity of square root with this nonnegative factor, followed
by positivity of `ρ`, yields the density formula. No replacement metric data,
assumed coordinate scaling, or determinant positivity hypothesis is used.

Source: standard conformal Riemannian calculus underlying the geometric L2
realization and the Uhlenbeck genericity input cited by Gu–Yau,
`critical-points.pdf`, p. 2. The exponential family uses `ρ = exp(2*t*φ)`, not
`exp(t*φ)`. Global volume, eigenbranches, and curvature variation are separate
results and are not asserted here.
-/

public section

open scoped Manifold ContDiff

namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

private lemma conformalMetric_componentMatrix (g : SmoothMetric M) (ρ : M → ℝ)
    (hρ : ContMDiff model 𝓘(ℝ, ℝ) ∞ ρ) (hρpos : ∀ x, 0 < ρ x)
    (p : M) (z : Plane) :
    Matrix.of (fun i j : Fin 2 ↦ metricComponent (conformalMetric g ρ hρ hρpos) p i j z) =
      ρ ((extChartAt model p).symm z) •
        Matrix.of (fun i j : Fin 2 ↦ metricComponent g p i j z) := by
  ext i j
  change metricComponent (conformalMetric g ρ hρ hρpos) p i j z =
    ρ ((extChartAt model p).symm z) * metricComponent g p i j z
  exact conformalMetric_inner g ρ hρ hρpos _ _ _

/-- A positive conformal factor scales the actual chart density by that factor
at the inverse-chart point, at every coordinate. -/
theorem metricDensity_conformalMetric (g : SmoothMetric M) (ρ : M → ℝ)
    (hρ : ContMDiff model 𝓘(ℝ, ℝ) ∞ ρ) (hρpos : ∀ x, 0 < ρ x)
    (p : M) (z : Plane) :
    metricDensity (conformalMetric g ρ hρ hρpos) p z =
      ρ ((extChartAt model p).symm z) * metricDensity g p z := by
  unfold metricDensity
  rw [conformalMetric_componentMatrix g ρ hρ hρpos, Matrix.det_smul]
  simp only [Fintype.card_fin]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hρpos _).le]

end CriticalPoint
