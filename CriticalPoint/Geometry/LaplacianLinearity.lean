module

public import CriticalPoint.Geometry.Gradient
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Real linearity of the original Riemannian Laplacian

For globally smooth real u,v and arbitrary real coefficients, use the original
ambient metric throughout. Actual Riesz duality and scalar manifold-derivative
rules give gradient linearity. Genuine gradient smoothness supplies every field
differentiability premise of the actual Levi-Civita addition/constant-scalar
rules. Linearity of its actual endomorphism trace finishes the Laplacian law.
The infinity-to-C1 step changes only a regularity proof, not metric data.
No compactness, separation, nonempty, PDE or nonzero-coefficient premise enters.
This supports genuine eigenfunction scaling and conformal-jet calculations;
normalization, jet realization and the final Gu–Yau theorems remain separate.
-/

public section

open Bundle
open scoped Manifold ContDiff

noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]

private lemma laplacianLinearity_gradient (u v : M → ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (hv : ContMDiff model 𝓘(ℝ, ℝ) ∞ v)
    (a b : ℝ) :
    gradient (fun y ↦ a * u y + b * v y) = a • gradient u + b • gradient v := by
  funext x
  have hdu := hu.mdifferentiableAt (x := x) (by simp)
  have hdv := hv.mdifferentiableAt (x := x) (by simp)
  have hda : MDifferentiableAt model 𝓘(ℝ, ℝ) (fun y ↦ a * u y) x :=
    (mdifferentiableAt_const (c := a)).mul hdu
  have hdb : MDifferentiableAt model 𝓘(ℝ, ℝ) (fun y ↦ b * v y) x :=
    (mdifferentiableAt_const (c := b)).mul hdv
  apply ext_inner_right ℝ
  intro w
  have hleft : inner ℝ (gradient (fun y ↦ a * u y + b * v y) x) w =
      mvfderiv model (fun y ↦ a * u y + b * v y) x w :=
    InnerProductSpace.toDual_symm_apply
  have hupair : inner ℝ (gradient u x) w = mvfderiv model u x w :=
    InnerProductSpace.toDual_symm_apply
  have hvpair : inner ℝ (gradient v x) w = mvfderiv model v x w :=
    InnerProductSpace.toDual_symm_apply
  change inner ℝ (gradient (fun y ↦ a * u y + b * v y) x) w =
    inner ℝ (a • gradient u x + b • gradient v x) w
  simp only [hleft, inner_add_left, real_inner_smul_left, hupair, hvpair]
  rw [mvfderiv_fun_add hda hdb, mvfderiv_fun_mul mdifferentiableAt_const hdu,
    mvfderiv_fun_mul mdifferentiableAt_const hdv]
  simp only [mvfderiv_const, smul_zero, add_zero, add_apply, smul_apply, smul_eq_mul]

variable [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

/-- The actual Laplace–Beltrami operator is real-linear on globally smooth functions. -/
theorem laplacian_linearCombination (u v : M → ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (hv : ContMDiff model 𝓘(ℝ, ℝ) ∞ v)
    (a b : ℝ) (x : M) :
    laplacian (fun y ↦ a * u y + b * v y) x =
      a * laplacian u x + b * laplacian v x := by
  let : IsContMDiffRiemannianBundle model 1 Plane (TangentSpace model : M → Type _) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let nabla := CovariantDerivative.leviCivitaConnection model M
  have hdgu := (gradient_contMDiff u hu).mdifferentiableAt (x := x) (by simp)
  have hdgv := (gradient_contMDiff v hv).mdifferentiableAt (x := x) (by simp)
  have hdga : MDifferentiableAt model model.tangent
      (fun y ↦ ((a • gradient u) y : TangentBundle model M)) x :=
    (mdifferentiableAt_const (c := a)).smul_section hdgu
  have hdgb : MDifferentiableAt model model.tangent
      (fun y ↦ ((b • gradient v) y : TangentBundle model M)) x :=
    (mdifferentiableAt_const (c := b)).smul_section hdgv
  have hLC : nabla (gradient (fun y ↦ a * u y + b * v y)) x =
      a • nabla (gradient u) x + b • nabla (gradient v) x := by
    rw [laplacianLinearity_gradient u v hu hv a b,
      nabla.isCovariantDerivativeOnUniv.add hdga hdgb,
      nabla.isCovariantDerivativeOnUniv.smul_const a hdgu,
      nabla.isCovariantDerivativeOnUniv.smul_const b hdgv]
  change LinearMap.trace ℝ (TangentSpace model x)
    (nabla (gradient (fun y ↦ a * u y + b * v y)) x).toLinearMap = _
  rw [hLC]
  change LinearMap.trace ℝ (TangentSpace model x)
    (a • (hessian u x).toLinearMap + b • (hessian v x).toLinearMap) = _
  simp only [map_add, map_smul, smul_eq_mul, laplacian]

end CriticalPoint
