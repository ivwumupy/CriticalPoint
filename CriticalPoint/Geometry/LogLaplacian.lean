module

public import CriticalPoint.Geometry.Gradient
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Tactic.Ring

/-!
# The logarithmic Laplacian for the actual metric

A globally smooth positive real function satisfies
`Δ(log f) = f⁻¹ Δf - (f⁻¹)^2 ‖grad f‖²` for the genuine metric gradient,
Levi-Civita Hessian, and trace Laplacian. No compactness, eigenfunction equation,
curvature identity, or assumed differential chain rule is required.

The scalar log chain rule and Riesz duality give `grad(log f) = f⁻¹ grad f`.
Apply the actual connection Leibniz law, take its trace, evaluate the resulting
rank-one trace, and use the scalar derivative of inversion. This is the
logarithmic-energy calculus for Gu–Yau, `critical-points.pdf`, §§2–5; their
positive smooth energy satisfies the hypotheses.
-/

@[expose] public section

open Bundle
open scoped Manifold ContDiff

noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]

private lemma mvfderiv_log_scalar {f : M → ℝ} {x : M}
    (hf : MDifferentiableAt model 𝓘(ℝ, ℝ) f x) (hx : f x ≠ 0)
    (v : TangentSpace model x) :
    mvfderiv model (fun y ↦ Real.log (f y)) x v = (f x)⁻¹ * mvfderiv model f x v := by
  change mvfderiv model (Real.log ∘ f) x v = _
  rw [mvfderiv_comp x (Real.hasDerivAt_log hx).differentiableAt.mdifferentiableAt hf]
  simp only [ContinuousLinearMap.comp_apply, mvfderiv_eq_fderiv]
  change fderiv ℝ Real.log (f x) (mvfderiv model f x v) = _
  rw [(Real.hasDerivAt_log hx).hasFDerivAt.fderiv]
  change mvfderiv model f x v * (f x)⁻¹ = _
  exact mul_comm _ _

private lemma mvfderiv_inv_scalar {f : M → ℝ} {x : M}
    (hf : MDifferentiableAt model 𝓘(ℝ, ℝ) f x) (hx : f x ≠ 0)
    (v : TangentSpace model x) :
    mvfderiv model (fun y ↦ (f y)⁻¹) x v =
      -((f x)⁻¹)^2 * mvfderiv model f x v := by
  change mvfderiv model ((fun t : ℝ ↦ t⁻¹) ∘ f) x v = _
  rw [mvfderiv_comp x (hasDerivAt_inv hx).differentiableAt.mdifferentiableAt hf]
  simp only [ContinuousLinearMap.comp_apply, mvfderiv_eq_fderiv]
  change fderiv ℝ (fun t : ℝ ↦ t⁻¹) (f x) (mvfderiv model f x v) = _
  rw [(hasDerivAt_inv hx).hasFDerivAt.fderiv]
  change mvfderiv model f x v * (-((f x)^2)⁻¹) = _
  simp only [inv_pow]
  ring

variable [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

local instance logLaplacianMetricC1 : IsContMDiffRiemannianBundle model 1 Plane
    (fun x : M ↦ TangentSpace model x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

local notation "∇" => CovariantDerivative.leviCivitaConnection model M

/-- The Laplacian of a smooth positive function's logarithm, for the actual metric. -/
theorem laplacian_log (f : M → ℝ) (hf : ContMDiff model 𝓘(ℝ, ℝ) ∞ f)
    (hpos : ∀ y, 0 < f y) (x : M) :
    laplacian (fun y ↦ Real.log (f y)) x =
      (f x)⁻¹ * laplacian f x - ((f x)⁻¹)^2 * ‖gradient f x‖^2 := by
  have hgrad : gradient (fun y ↦ Real.log (f y)) =
      (fun y ↦ (f y)⁻¹ • gradient f y) := by
    funext y
    apply ext_inner_right ℝ
    intro v
    have hglog : inner ℝ (gradient (fun z ↦ Real.log (f z)) y) v =
        mvfderiv model (fun z ↦ Real.log (f z)) y v :=
      InnerProductSpace.toDual_symm_apply
    have hgf : inner ℝ (gradient f y) v = mvfderiv model f y v :=
      InnerProductSpace.toDual_symm_apply
    rw [hglog, mvfderiv_log_scalar (hf.mdifferentiableAt (by simp)) (hpos y).ne',
      real_inner_smul_left, hgf]
  have hgf := (gradient_contMDiff f hf).mdifferentiableAt (x := x) (by simp)
  have hinv := (hf.inv₀ (fun y ↦ (hpos y).ne')).mdifferentiableAt (x := x) (by simp)
  have hprod : ∇ (fun y ↦ (f y)⁻¹ • gradient f y) x =
      (f x)⁻¹ • ∇ (gradient f) x +
        (mvfderiv model (fun y ↦ (f y)⁻¹) x).smulRight (gradient f x) :=
    (∇).isCovariantDerivativeOnUniv.leibniz hgf hinv
  unfold laplacian hessian
  rw [hgrad, hprod]
  change LinearMap.trace ℝ (TangentSpace model x)
      ((f x)⁻¹ • (∇ (gradient f) x).toLinearMap +
        (mvfderiv model (fun y ↦ (f y)⁻¹) x).toLinearMap.smulRight (gradient f x)) = _
  rw [map_add, map_smul, LinearMap.trace_smulRight]
  change (f x)⁻¹ * laplacian f x +
      mvfderiv model (fun y ↦ (f y)⁻¹) x (gradient f x) = _
  rw [mvfderiv_inv_scalar (hf.mdifferentiableAt (by simp)) (hpos x).ne']
  have hnorm : mvfderiv model f x (gradient f x) = ‖gradient f x‖^2 := by
    rw [← InnerProductSpace.toDual_symm_apply]
    exact real_inner_self_eq_norm_sq _
  rw [hnorm]
  simp only [laplacian, hessian, sub_eq_add_neg, neg_mul]

end CriticalPoint
