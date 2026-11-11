module

public import CriticalPoint.Geometry.EndomorphismDerivative

/-!
# Canonical divergence of a tangent endomorphism

The divergence of a tangent endomorphism field is defined without choosing a
basis or a frame. For the actual covariant derivative `dQ` at `x`, the map
`v ↦ trace (X ↦ dQ X v)` is linear. It is continuous because the tangent fiber
is finite-dimensional. Its inverse under the exact ambient Riemannian metric
dual is `endomorphismDivergence Q x`; `inner_endomorphismDivergence` proves
the defining trace pairing with every tangent vector.

This contracts the differentiation direction with the output, then raises
the remaining covector. In an orthonormal frame the convention is
`∑ i, (∇_{eᵢ}Q)* eᵢ`, with adjoint on the differentiated endomorphism. For a
locally symmetric differentiable field it agrees with `∑ i, (∇_{eᵢ}Q)eᵢ`,
as in the source's projection and Hessian applications. No symmetry is
required for this definition or its metric-duality identity.

The construction uses the actual `endomorphismDerivative`, including its
documented zero fallback where `Q` is not Hom-bundle differentiable. The
trace pairing is algebraic and therefore needs no additional differentiability
premise; it does not assert ordinary differentiability at those fallback points.

This supplies the canonical contraction needed in Gu–Yau §5.3, Proposition
5.5, and in the Hessian divergence identities. The rank-one divergence
formula, the differential balances of the limit, and the frame/Killing
assembly are separate results, not assumptions or claims of this module.
-/

@[expose] public section

open Bundle
open scoped Manifold ContDiff

noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

/-- The derivative/output contraction of an endomorphism field, raised using
exact ambient metric duality. The definition is independent of any frame. -/
def endomorphismDivergence
    (Q : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y) (x : M) :
    TangentSpace model x :=
  (InnerProductSpace.toDual ℝ (TangentSpace model x)).symm
    (((LinearMap.trace ℝ (TangentSpace model x)).comp
      ((ContinuousLinearMap.coeLM ℝ).comp
        (endomorphismDerivative Q x).flip.toLinearMap)).toContinuousLinearMap)

/-- Metric duality identifies the canonical divergence with the trace of the
actual covariant derivative, after fixing its second tangent argument. -/
theorem inner_endomorphismDivergence
    (Q : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y) (x : M)
    (v : TangentSpace model x) :
    inner ℝ (endomorphismDivergence Q x) v =
      LinearMap.trace ℝ (TangentSpace model x)
        (((endomorphismDerivative Q x).flip v).toLinearMap) := by
  exact InnerProductSpace.toDual_symm_apply

end CriticalPoint
