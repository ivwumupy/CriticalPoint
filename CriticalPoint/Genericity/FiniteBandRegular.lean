module

public import CriticalPoint.Spectral.CompactGeometricResolvent
public import CriticalPoint.Geometry.MetricTopology

/-!
# The shared finite-band regular-eigenfunction condition

For the actual metric resolvent, the closed bands
`[1/(N+2), 1-1/(N+2)]` lie in the positive Laplacian spectral range `(0,1)`.
`MetricHasSimpleRegularBand` requires simplicity throughout this band and
Morse/regular-zero properties for every actual smooth eigenfunction whose
positive eigenvalue corresponds to a resolvent value in the same band.

This common predicate lets the openness and density proofs proceed independently.
Their residual intersection supplies the regular-eigenfunction input of Gu–Yau,
`critical-points.pdf`, Theorem 1.2, p. 2, cited from Uhlenbeck's Theorem 8.
The metric instance, resolvent, eigenfunction equation and C-infinity topology
are exactly the production ones. This module defines the condition; it does
not assert openness, density or genericity.
-/

@[expose] public section

open Bundle
open scoped Manifold ContDiff
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M]

/-- Simple resolvent spectrum and regular actual eigenfunctions on one closed
positive spectral band. -/
def MetricHasSimpleRegularBand (g : SmoothMetric M) (N : ℕ) : Prop :=
  (∀ μ : ℝ, 1 / (N + 2 : ℝ) ≤ μ → μ ≤ 1 - 1 / (N + 2 : ℝ) →
    Module.finrank ℝ (Module.End.eigenspace (geometricResolvent g).toLinearMap μ) ≤ 1) ∧
  (letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
   ∀ (u : M → ℝ) (lam : ℝ), IsEigenfunction u lam → 0 < lam →
     1 / (N + 2 : ℝ) ≤ (lam + 1)⁻¹ → (lam + 1)⁻¹ ≤ 1 - 1 / (N + 2 : ℝ) →
     IsMorse u ∧ ZeroIsRegular u)

end CriticalPoint
