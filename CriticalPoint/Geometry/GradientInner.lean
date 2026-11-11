module

public import CriticalPoint.Geometry.Surface
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Gradient of the actual metric inner product of two fields

For tangent fields `X,Y` that are C∞ only at `x`, the gradient of their scalar
metric pairing is `(∇X x).adjoint (Y x) + (∇Y x).adjoint (X x)`. The adjoints,
Riesz gradient, tangent norms and Levi-Civita connection all use the caller's
actual smooth Riemannian metric. Neither field must be globally smooth or
nonvanishing, and no flat or orthonormal frame is assumed.

The native smooth bundle-inner operation gives scalar regularity. Actual
metric compatibility, evaluated on a genuine center extension of an arbitrary
tangent vector, computes its differential. Riesz duality and the two real
adjoint pairing identities then identify the gradient. Only the metric's
proof-only C∞-to-C1 certificate is introduced.

Source role: the standard metric-product calculus for the Killing-invariant
argument underlying Beig–Chruściel–Schoen's no-local-Killing genericity input
to Gu–Yau, `critical-points.pdf`, Theorem 1.2. In particular this formula applies
to `Y = grad f`; actual Hessian self-adjointness and the Killing skew equation
then give `grad(X f) = Hess f (X) - (∇X)(grad f)`. Laplacian commutation and
preservation of curvature invariants are separate results, not asserted here.
-/

@[expose] public section

open Bundle ContinuousLinearMap
open scoped Manifold ContDiff

noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

local instance gradientInnerMetricC1 : IsContMDiffRiemannianBundle model 1 Plane
    (fun x : M ↦ TangentSpace model x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

local notation "∇" => CovariantDerivative.leviCivitaConnection model M

/-- The actual Riemannian gradient of a metric pairing, requiring smoothness
of its two tangent fields only at the evaluation point. -/
theorem gradient_inner_eq_adjoint (X Y : ∀ y : M, TangentSpace model y) {x : M}
    (hX : ContMDiffAt model model.tangent ∞ (fun y ↦ (X y : TangentBundle model M)) x)
    (hY : ContMDiffAt model model.tangent ∞ (fun y ↦ (Y y : TangentBundle model M)) x) :
    gradient (fun y ↦ inner ℝ (X y) (Y y)) x =
      (∇ X x).adjoint (Y x) + (∇ Y x).adjoint (X x) := by
  apply ext_inner_right ℝ
  intro v
  have hgrad : inner ℝ (gradient (fun y ↦ inner ℝ (X y) (Y y)) x) v =
      mvfderiv model (fun y ↦ inner ℝ (X y) (Y y)) x v :=
    InnerProductSpace.toDual_symm_apply
  have hmetric := CovariantDerivative.isMetricCompatible_leviCivitaConnection model (M := M)
  have hd := hmetric.mvfderiv_inner_eq (FiberBundle.extend Plane v)
    (hX.mdifferentiableAt (by simp)) (hY.mdifferentiableAt (by simp))
  rw [hgrad, inner_add_left, adjoint_inner_left, adjoint_inner_left]
  simpa only [FiberBundle.extend_apply_self, real_inner_comm (∇ X x v) (Y x)] using hd

end CriticalPoint
