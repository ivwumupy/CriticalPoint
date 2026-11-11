module

public import CriticalPoint.Geometry.MetricTopology
public import CriticalPoint.Asymptotics.RigidityReduction

/-!
# Residual-set assembly for the growth conclusion

Intersect the residual set of metrics with regular eigenfunctions and the
residual set with no local Killing fields. For every metric in the intersection,
the fixed-metric reduction from local rigidity supplies the uniform threshold.
The metric space carries the actual coordinate C-infinity topology defined
in `CriticalPoint.Geometry.MetricTopology`.

Source: Gu–Yau, `critical-points.pdf`, p. 2. This helper exposes local rigidity
and the two residual genericity statements as explicit hypotheses.
`Asymptotics.GenericGrowth` discharges them with `metric_has_rigidity`,
`generic_regular_eigenfunctions` and `generic_no_local_killing` to prove
Theorem 1.2.
-/

public section

open Bundle Filter
open scoped Manifold ContDiff
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

theorem generic_growth_of_rigidity_and_genericity
    (hrigidity : ∀ g : SmoothMetric M, MetricHasRigidity g)
    (hregular : {g : SmoothMetric M | MetricHasRegularEigenfunctions g} ∈
      residual (SmoothMetric M))
    (hnoKilling : {g : SmoothMetric M | MetricHasNoLocalKillingField g} ∈
      residual (SmoothMetric M)) : GenericGrowthStatement M := by
  change ∀ᶠ g in residual (SmoothMetric M), MetricHasGrowth g
  filter_upwards [hregular, hnoKilling] with g hg hn
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  exact growth_of_rigidity (hrigidity g) hg hn

end CriticalPoint
