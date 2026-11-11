module

public import CriticalPoint.Geometry.EndomorphismDivergence

/-!
# The trace product rule for an endomorphism acting on a vector field

For a tangent endomorphism field `Q` and vector field `V`, both differentiable
at the evaluation point in their actual bundles, the trace of the Levi-Civita
derivative of `Q V` is `inner (endomorphismDivergence Q) V` plus the trace of
`Q` composed with the derivative of `V`. The existing smooth ambient
Riemannian metric and its tangent-fiber norms are unchanged. No self-adjointness
or regularity away from the point is required.

The actual induced endomorphism derivative already differentiates evaluation
on a differentiable section. Rearranging that formula in every direction
proves equality of continuous linear maps, not merely of scalar contractions.
Taking its trace and applying `inner_endomorphismDivergence` gives the result.
The divergence convention contracts the differentiation direction with the
output; thus the formula is valid for arbitrary, not just symmetric, `Q`.

This is the product-divergence step in the Hessian/gradient energy-Laplacian
and Bochner calculation used in Gu–Yau, `critical-points.pdf`, §2. The Hessian
divergence/curvature identity and the final Bochner assembly are separate
results, not assumed product laws in this module.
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

local instance endomorphismProductDivergenceMetricC1 :
    IsContMDiffRiemannianBundle model 1 Plane
      (fun x : M ↦ TangentSpace model x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

local notation "∇" => CovariantDerivative.leviCivitaConnection model M

private lemma leviCivita_endomorphism_apply_eq
    (Q : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y)
    (V : ∀ y : M, TangentSpace model y) {x : M}
    (hQ : MDifferentiableAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane))
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y (Q y)) x)
    (hV : MDifferentiableAt model model.tangent (fun y ↦ (V y : TangentBundle model M)) x) :
    ∇ (fun y ↦ Q y (V y)) x =
      (endomorphismDerivative Q x).flip (V x) + (Q x).comp (∇ V x) := by
  ext X
  change ∇ (fun y ↦ Q y (V y)) x X =
    endomorphismDerivative Q x X (V x) + Q x (∇ V x X)
  exact (eq_sub_iff_add_eq.mp (endomorphismDerivative_apply Q hQ V hV X)).symm

/-- The actual trace product rule for an endomorphism applied to a vector field,
requiring only pointwise bundle differentiability and no self-adjointness. -/
theorem trace_leviCivita_endomorphism_apply
    (Q : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y)
    (V : ∀ y : M, TangentSpace model y) {x : M}
    (hQ : MDifferentiableAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane))
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y (Q y)) x)
    (hV : MDifferentiableAt model model.tangent (fun y ↦ (V y : TangentBundle model M)) x) :
    LinearMap.trace ℝ (TangentSpace model x)
        (∇ (fun y ↦ Q y (V y)) x).toLinearMap =
      inner ℝ (endomorphismDivergence Q x) (V x) +
        LinearMap.trace ℝ (TangentSpace model x) ((Q x).comp (∇ V x)).toLinearMap := by
  rw [leviCivita_endomorphism_apply_eq Q V hQ hV,
    ContinuousLinearMap.toLinearMap_add, map_add, inner_endomorphismDivergence]

end CriticalPoint
