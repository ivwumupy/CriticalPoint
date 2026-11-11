module

public import CriticalPoint.Geometry.Gradient
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import CriticalPoint.Geometry.LogLaplacian
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Exponentials for the original Riemannian Laplacian

For a globally smooth real function u, the genuine gradient and trace Laplacian
of the original metric satisfy Δ(exp u) = exp(u) (Δu + ‖grad u‖²).
Only smoothness of the surface, its given metric, and u are required: no
compactness, separation, eigenfunction equation, or sign assumption on u enters.

The native scalar exponential derivative and the same metric's real Riesz
pairing give grad(exp u) = exp(u) • grad u. Apply the already proved logarithmic
Laplacian to the smooth positive function exp(u), cancel log_exp, simplify the
actual scalar-multiple norm, and rearrange using exp(u) ≠ 0. Thus no new general
chain-rule or Hessian infrastructure is introduced and no metric data are changed.

This derives the exponential calculus from the logarithmic-energy identity in
`CriticalPoint.Geometry.LogLaplacian`, supporting conformal perturbations in the
Gu–Yau development. Finite invariant responses, jets and genericity remain separate.
-/

open Bundle
open scoped Manifold ContDiff

noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]

private lemma laplacianExponential_mvfderiv_exp {u : M → ℝ} {x : M}
    (hu : MDifferentiableAt model 𝓘(ℝ, ℝ) u x) (v : TangentSpace model x) :
    mvfderiv model (fun y ↦ Real.exp (u y)) x v =
      Real.exp (u x) * mvfderiv model u x v := by
  change mvfderiv model (Real.exp ∘ u) x v = _
  rw [mvfderiv_comp x (Real.hasDerivAt_exp (u x)).differentiableAt.mdifferentiableAt hu]
  simp only [ContinuousLinearMap.comp_apply, mvfderiv_eq_fderiv]
  change fderiv ℝ Real.exp (u x) (mvfderiv model u x v) = _
  rw [(Real.hasDerivAt_exp (u x)).hasFDerivAt.fderiv]
  change mvfderiv model u x v * Real.exp (u x) = _
  exact mul_comm _ _

variable [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]

private lemma laplacianExponential_gradient_exp {u : M → ℝ} {x : M}
    (hu : MDifferentiableAt model 𝓘(ℝ, ℝ) u x) :
    gradient (fun y ↦ Real.exp (u y)) x = Real.exp (u x) • gradient u x := by
  apply ext_inner_right ℝ
  intro v
  have hexppair : inner ℝ (gradient (fun y ↦ Real.exp (u y)) x) v =
      mvfderiv model (fun y ↦ Real.exp (u y)) x v :=
    InnerProductSpace.toDual_symm_apply
  have hupair : inner ℝ (gradient u x) v = mvfderiv model u x v :=
    InnerProductSpace.toDual_symm_apply
  rw [hexppair, laplacianExponential_mvfderiv_exp hu v, real_inner_smul_left, hupair]

variable [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

/-- The exponential Laplacian identity for the actual original smooth metric. -/
public theorem laplacian_exp (u : M → ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (x : M) :
    laplacian (fun y ↦ Real.exp (u y)) x =
      Real.exp (u x) * (laplacian u x + ‖gradient u x‖ ^ 2) := by
  have hexp : ContMDiff model 𝓘(ℝ, ℝ) ∞ (fun y ↦ Real.exp (u y)) :=
    Real.contDiff_exp.contMDiff.comp hu
  have he : Real.exp (u x) ≠ 0 := (Real.exp_pos (u x)).ne'
  have hlog := laplacian_log (fun y ↦ Real.exp (u y)) hexp
    (fun y ↦ Real.exp_pos (u y)) x
  simp only [Real.log_exp] at hlog
  have hnorm : ((Real.exp (u x))⁻¹) ^ 2 *
      ‖gradient (fun y ↦ Real.exp (u y)) x‖ ^ 2 = ‖gradient u x‖ ^ 2 := by
    rw [laplacianExponential_gradient_exp (hu.mdifferentiableAt (by simp)), norm_smul,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos (u x))]
    field_simp [he]
  rw [hnorm] at hlog
  field_simp [he] at hlog
  nlinarith [hlog]

end CriticalPoint
