module

public import CriticalPoint.Geometry.ChartHessianNondegeneracy

/-!
# Metric independence of Morse nondegeneracy

For any two smooth Riemannian metrics on the actual smooth surface, a scalar
function is Morse for one metric exactly when it is Morse for the other.
Each predicate uses the precise bundle instance belonging to its metric.
Smoothness is part of `IsMorse`; compactness and an eigenfunction equation
are not required.

At each critical point, use the chart centered there. The intrinsic Hessian
is bijective exactly when the second coordinate derivative is surjective,
by `hessian_bijective_iff_chart_second_derivative_surjective`. Applying this
comparison for both metrics transfers nondegeneracy through the same coordinate
derivative. Smoothness and the critical set are already metric-independent.

This transfers fixed-metric transversality conclusions to varying metrics in
the finite-band density argument. Source: Gu–Yau, `critical-points.pdf`, p. 2,
§2.1, defines Morse functions by nonsingularity of the Levi-Civita Hessian;
the genericity input on the same page requires this property for varying metrics.
-/

open Bundle
open scoped Manifold ContDiff

noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

private theorem isMorse_metric_imp (g h : SmoothMetric M) (u : M → ℝ) :
    (letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
     IsMorse u) →
    (letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨h.toRiemannianMetric⟩
     IsMorse u) := by
  intro hu
  refine ⟨hu.1, ?_⟩
  intro x hx
  have hinv : (extChartAt model x).symm (extChartAt model x x) = x :=
    extChartAt_to_inv x
  have hcrit : (extChartAt model x).symm (extChartAt model x x) ∈ criticalSet u := by
    simpa only [extChartAt_to_inv] using hx
  have hcoord : Function.Surjective
      (fderiv ℝ (fderiv ℝ (u ∘ (extChartAt model x).symm)) (extChartAt model x x)) := by
    let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    apply (hessian_bijective_iff_chart_second_derivative_surjective
      u hu.1 x (extChartAt model x x) (mem_extChartAt_target (I := model) x) hcrit).mp
    exact hinv.symm ▸ hu.2 x hx
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨h.toRiemannianMetric⟩
  have hH := (hessian_bijective_iff_chart_second_derivative_surjective
    u hu.1 x (extChartAt model x x) (mem_extChartAt_target (I := model) x) hcrit).mpr hcoord
  exact hinv ▸ hH

/-- Morse nondegeneracy is independent of the smooth Riemannian metric, using
each metric's exact Riemannian bundle instance. -/
public theorem isMorse_metric_iff (g h : SmoothMetric M) (u : M → ℝ) :
    (letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
     IsMorse u) ↔
    (letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨h.toRiemannianMetric⟩
     IsMorse u) :=
  ⟨isMorse_metric_imp g h u, isMorse_metric_imp h g u⟩

end CriticalPoint
