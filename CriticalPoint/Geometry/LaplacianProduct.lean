module

public import CriticalPoint.Geometry.Gradient
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Tactic.Ring

/-!
# The actual Riemannian Laplacian product rule

The div-grad Laplacian of two smooth real functions satisfies
`laplacian (u*v) = u*laplacian v + v*laplacian u + 2*inner (gradient u) (gradient v)`.
Every gradient, Levi-Civita derivative and canonical trace uses the original
smooth Riemannian metric. No compactness, separation, eigenfunction equation,
or supplied gradient-product identity is needed.

Metric Riesz duality and scalar manifold differentiation first give the actual
gradient product identity. Smooth gradients and the scalar product rules give
the point differentiability required by Levi-Civita addition and Leibniz.
Tracing the two scaled Hessians and the two rank-one maps gives the formula;
real inner-product symmetry combines the cross terms. Lowering metric
smoothness to C1 inside the proof changes no underlying geometric data.

This standard Riemannian identity uses the sign convention of Gu–Yau, §2, and
supplies a differentiation rule for later conformal curvature-invariant
variations. It does not assert genericity or realize any finite jets.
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

omit [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private theorem laplacianProduct_gradient_mul
    (u v : M → ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u)
    (hv : ContMDiff model 𝓘(ℝ, ℝ) ∞ v) :
    gradient (u * v) = u • gradient v + v • gradient u := by
  funext x
  have hdu := hu.mdifferentiableAt (x := x) (by simp)
  have hdv := hv.mdifferentiableAt (x := x) (by simp)
  change gradient (u * v) x = u x • gradient v x + v x • gradient u x
  apply ext_inner_right ℝ
  intro w
  have hprod : inner ℝ (gradient (u * v) x) w = mvfderiv model (u * v) x w :=
    InnerProductSpace.toDual_symm_apply
  have hgu : inner ℝ (gradient u x) w = mvfderiv model u x w :=
    InnerProductSpace.toDual_symm_apply
  have hgv : inner ℝ (gradient v x) w = mvfderiv model v x w :=
    InnerProductSpace.toDual_symm_apply
  rw [hprod, mvfderiv_mul hdu hdv]
  simp only [add_apply, smul_apply, smul_eq_mul,
    inner_add_left, inner_smul_left, RCLike.conj_to_real, hgu, hgv]

/-- The product rule for the actual div-grad Laplacian of smooth real functions,
with all operators computed using the original Riemannian metric. -/
theorem laplacian_mul (u v : M → ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u)
    (hv : ContMDiff model 𝓘(ℝ, ℝ) ∞ v) (x : M) :
    laplacian (u * v) x = u x * laplacian v x + v x * laplacian u x +
      2 * inner ℝ (gradient u x) (gradient v x) := by
  let : IsContMDiffRiemannianBundle model 1 Plane (TangentSpace model : M → Type _) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let nabla := CovariantDerivative.leviCivitaConnection model M
  have hdu := hu.mdifferentiableAt (x := x) (by simp)
  have hdv := hv.mdifferentiableAt (x := x) (by simp)
  have hdgu := (gradient_contMDiff u hu).mdifferentiableAt (x := x) (by simp)
  have hdgv := (gradient_contMDiff v hv).mdifferentiableAt (x := x) (by simp)
  have hLC : nabla (gradient (u * v)) x =
      (u x • hessian v x + (mvfderiv model u x).smulRight (gradient v x)) +
      (v x • hessian u x + (mvfderiv model v x).smulRight (gradient u x)) := by
    rw [laplacianProduct_gradient_mul u v hu hv,
      nabla.isCovariantDerivativeOnUniv.add (hdu.smul_section hdgv) (hdv.smul_section hdgu),
      nabla.isCovariantDerivativeOnUniv.leibniz hdgv hdu,
      nabla.isCovariantDerivativeOnUniv.leibniz hdgu hdv]
    rfl
  change LinearMap.trace ℝ (TangentSpace model x)
    (nabla (gradient (u * v)) x).toLinearMap = _
  rw [hLC]
  change LinearMap.trace ℝ (TangentSpace model x)
    ((u x • (hessian v x).toLinearMap +
      (mvfderiv model u x).toLinearMap.smulRight (gradient v x)) +
    (v x • (hessian u x).toLinearMap +
      (mvfderiv model v x).toLinearMap.smulRight (gradient u x))) = _
  rw [map_add, map_add, map_add, map_smul, map_smul,
    LinearMap.trace_smulRight, LinearMap.trace_smulRight]
  change (u x * laplacian v x + mvfderiv model u x (gradient v x)) +
    (v x * laplacian u x + mvfderiv model v x (gradient u x)) = _
  have huv : mvfderiv model u x (gradient v x) =
      inner ℝ (gradient u x) (gradient v x) := InnerProductSpace.toDual_symm_apply.symm
  have hvu : mvfderiv model v x (gradient u x) =
      inner ℝ (gradient v x) (gradient u x) := InnerProductSpace.toDual_symm_apply.symm
  rw [huv, hvu, real_inner_comm (gradient v x) (gradient u x)]
  ring

end CriticalPoint
