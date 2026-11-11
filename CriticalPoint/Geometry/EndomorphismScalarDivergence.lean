module

public import CriticalPoint.Geometry.EndomorphismDivergence
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Tactic.Module

/-!
# Scalar multiplication of the actual endomorphism divergence

For a scalar function `f` and tangent endomorphism field `Q` differentiable only
at `x` in their actual bundles, the derivative/output contraction satisfies
`div(f Q) = f div Q + Q* grad f`. The adjoint is essential for a general `Q`;
no self-adjointness, regularity away from `x`, or alternate metric is assumed.

Apply the genuine endomorphism-derivative evaluation law to a smooth canonical
extension of a fiber vector. Actual Hom scalar-multiplication regularity and
Levi-Civita Leibniz give the covariant product rule. Fix that fiber vector and
take the direction/output trace; the rank-one trace is `df(Q w)`. The unchanged
metric Riesz map and adjoint identify this covector with `Q* grad f`.

This product rule supplies the scalar-weighted Hessian divergence needed for
the auxiliary tensor identities in Gu–Yau, `critical-points.pdf`, §§2–3. It
proves neither the eigenfunction equation nor the subsequent projection balance.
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

local instance endomorphismScalarDivergenceMetricC1 :
    IsContMDiffRiemannianBundle model 1 Plane (fun x : M ↦ TangentSpace model x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

local notation "∇" => CovariantDerivative.leviCivitaConnection model M

private lemma scalar_endomorphism_derivative_apply
    (f : M → ℝ) (Q : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y)
    {x : M} (hf : MDifferentiableAt model 𝓘(ℝ, ℝ) f x)
    (hQ : MDifferentiableAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane))
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y (Q y)) x)
    (v w : TangentSpace model x) :
    endomorphismDerivative (fun y ↦ f y • Q y) x v w =
      f x • endomorphismDerivative Q x v w + mvfderiv model f x v • Q x w := by
  let W : ∀ y : M, TangentSpace model y := FiberBundle.extend Plane w
  have hWs : ContMDiffAt model model.tangent ∞
      (fun y ↦ (W y : TangentBundle model M)) x :=
    FiberBundle.contMDiffAt_extend model Plane w
  have hW := hWs.mdifferentiableAt (by simp)
  have hWx : W x = w := FiberBundle.extend_apply_self Plane w
  have hfQ : MDifferentiableAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane))
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z)
        y (f y • Q y)) x := hf.smul_section hQ
  have hQW := hQ.clm_bundle_apply hW
  rw [← hWx, endomorphismDerivative_apply (fun y ↦ f y • Q y) hfQ W hW,
    endomorphismDerivative_apply Q hQ W hW]
  change ∇ (f • (fun y ↦ Q y (W y))) x v - f x • Q x (∇ W x v) = _
  rw [(∇).isCovariantDerivativeOnUniv.leibniz hQW hf]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  module

/-- The genuine scalar product rule for derivative/output divergence; the
adjoint is retained for an arbitrary, not necessarily symmetric, endomorphism. -/
theorem endomorphismDivergence_smul
    (f : M → ℝ) (Q : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y)
    {x : M} (hf : MDifferentiableAt model 𝓘(ℝ, ℝ) f x)
    (hQ : MDifferentiableAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane))
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y (Q y)) x) :
    endomorphismDivergence (fun y ↦ f y • Q y) x =
      f x • endomorphismDivergence Q x + (Q x).adjoint (gradient f x) := by
  apply ext_inner_right ℝ
  intro w
  have hd : (endomorphismDerivative (fun y ↦ f y • Q y) x).flip w =
      f x • (endomorphismDerivative Q x).flip w +
        (mvfderiv model f x).smulRight (Q x w) := by
    ext v
    exact scalar_endomorphism_derivative_apply f Q hf hQ v w
  rw [inner_endomorphismDivergence, hd, ContinuousLinearMap.toLinearMap_add,
    ContinuousLinearMap.toLinearMap_smul, map_add, map_smul]
  change f x * LinearMap.trace ℝ (TangentSpace model x)
      ((endomorphismDerivative Q x).flip w).toLinearMap +
    LinearMap.trace ℝ (TangentSpace model x)
      ((mvfderiv model f x).toLinearMap.smulRight (Q x w)) = _
  rw [LinearMap.trace_smulRight, inner_add_left, real_inner_smul_left,
    inner_endomorphismDivergence, ContinuousLinearMap.adjoint_inner_left]
  change f x * _ + mvfderiv model f x (Q x w) = f x * _ + _
  congr 1
  exact (InnerProductSpace.toDual_symm_apply).symm

end CriticalPoint
