module

public import CriticalPoint.Spectral.GeometricResolvent
public import CriticalPoint.Spectral.H1Compactness
public import CriticalPoint.Spectral.CompactEigenvalues

/-!
# Compactness and finite spectral windows of the actual metric resolvent

For the original smooth metric on a compact Hausdorff smooth Borel surface,
the actual L2 resolvent `geometricResolvent g` is compact. Consequently its
real eigenvalues outside any prescribed neighborhood of zero form a finite
set. No connectedness, nonemptiness, or scalar elliptic regularity hypothesis
is required.

The geometric resolvent is the composition of the actual H1-to-L2 inclusion
with its Hilbert adjoint. The inclusion is compact by the proved finite-chart
Rellich theorem and the completion argument in `H1Compactness`; precomposition
with the bounded adjoint preserves compactness. The actual resolvent is
symmetric by its existing positivity theorem. The compact symmetric operator
spectral-window theorem then gives the principal finiteness conclusion.
All maps, Hilbert structures, and measures here remain the original metric
ones. Smoothness of arbitrary eigenvectors and their identification with
smooth metric Laplacian eigenfunctions are separate later steps.

Source role: the compact-resolvent prerequisite underlying the metric
spectral genericity input of Uhlenbeck, *Generic properties of eigenfunctions*
(1976), cited by Gu–Yau, `critical-points.pdf`, Theorem 1.2.
-/

public section

open Bundle Set MeasureTheory
open scoped Manifold ContDiff

namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

/-- The original metric L2 resolvent is compact because its actual H1 inclusion is compact. -/
theorem isCompactOperator_geometricResolvent (g : SmoothMetric M) :
    IsCompactOperator (geometricResolvent g) :=
  (isCompactOperator_h1ToL2 g).comp_clm (h1RieszSolution g)

/-- The actual metric resolvent has only finitely many eigenvalues in any spectral
window whose absolute values have a prescribed strictly positive lower bound. -/
theorem finite_geometricResolvent_eigenvalues_away_from_zero (g : SmoothMetric M)
    {ε : ℝ} (hε : 0 < ε) :
    {μ : ℝ | Module.End.HasEigenvalue (geometricResolvent g).toLinearMap μ ∧ ε ≤ |μ|}.Finite :=
  finite_eigenvalues_away_from_zero (geometricResolvent g)
    (isCompactOperator_geometricResolvent g) (geometricResolvent_isSymmetric g) hε

end CriticalPoint
