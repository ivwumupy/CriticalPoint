module

public import CriticalPoint.RevisedStatements

/-! Comparator targets for Gu–Yau, `critical-points-v3.pdf`, pp. 1–2.
The placeholders belong to the challenge module only. -/

open Bundle
open scoped Manifold ContDiff
namespace CriticalPoint.MainTheorems

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
  [CompactSpace M] [ConnectedSpace M] [T2Space M]

/-- Theorem 1.1. A common finite critical count forces a global symmetry. -/
public theorem global_killing_of_bounded_critical_sequence
    (hM : SurfaceOrientable M) (g : SmoothMetric M) (hs : HasFiniteCriticalSequence g) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    HasGlobalKillingField (M := M) := by
  sorry

/-- Theorem 1.2, on any surface smoothly diffeomorphic to the standard sphere. -/
public theorem theorem_1_2 (hM : IsSphereSurface M) (g : SmoothMetric M) :
    CriticalCountsDiverge g := by
  sorry

/-- Theorem 1.3. Both the diffeomorphism type and the metric are determined. -/
public theorem theorem_1_3 (hM : SurfaceOrientable M)
    (g : SmoothMetric M) (hs : HasFiniteCriticalSequence g) :
    IsTorusSurface M ∧ HasTorusMetricPresentation g := by
  sorry

end CriticalPoint.MainTheorems
