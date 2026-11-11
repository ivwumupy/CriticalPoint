module

public import CriticalPoint.Asymptotics.CriticalCountGrowth
import CriticalPoint.Asymptotics.RigidityWithoutRegularity
import CriticalPoint.Genericity.NoLocalKilling

/-! The unnumbered generic-growth corollary in the introduction of
`critical-points-v3.pdf`. Finite-critical local rigidity applies to every
metric in the residual set without local Killing fields. -/

open scoped Manifold ContDiff
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [CompactSpace M] [ConnectedSpace M] [T2Space M]

public theorem generic_growth : GenericGrowthStatement M := by
  change ∀ᶠ g in residual (SmoothMetric M), MetricHasGrowth g
  filter_upwards [generic_no_local_killing (M := M)] with g hg
  exact (metricHasGrowth_iff_criticalCountsDiverge g).2
    ((criticalCountsDiverge_iff_no_finite_sequence g).2 fun hs ↦
      hg (metric_has_rigidity_of_finite_critical_sequence g hs))

end CriticalPoint
