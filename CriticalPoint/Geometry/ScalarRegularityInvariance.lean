module

public import CriticalPoint.Geometry.Surface
import CriticalPoint.Geometry.Gradient
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Morse and regular-zero invariance under nonzero scalar multiplication

On the actual smooth surface with its caller-supplied smooth Riemannian bundle,
`morse_regular_smul_iff` preserves the Morse and regular-zero conditions under
multiplication by any nonzero real scalar. No eigenfunction equation, positivity,
compactness or measure is required.

The manifold differential scales by the scalar, and metric duality gives the
same scaling for the gradient. Smoothness of the gradient permits the actual
Levi-Civita constant-scalar rule, giving Hessian scaling with the same metric
instance. Multiplication by a nonzero scalar preserves the critical set and
the required bijectivity and surjectivity. Scaling back by the inverse proves
the converse, including smoothness of the original function.

Source: Gu–Yau, `critical-points.pdf`, p. 2, the all-eigenfunction formulation
of Uhlenbeck's Theorem 8 and the Hessian definition of Morse in §2.1. This
elementary invariance transfers normalized representatives to every nonzero
eigenfunction in a simple eigenspace.
-/

open Bundle
open scoped Manifold ContDiff

noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]

private lemma scalarRegularity_mfderiv (u : M → ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (c : ℝ) (x : M) :
    mfderiv model 𝓘(ℝ, ℝ) (fun y ↦ c * u y) x =
      c • mfderiv model 𝓘(ℝ, ℝ) u x := by
  ext v
  change mvfderiv model (fun y ↦ c * u y) x v = c * mvfderiv model u x v
  rw [mvfderiv_fun_mul mdifferentiableAt_const (hu.mdifferentiableAt (by simp)),
    mvfderiv_const]
  simp only [add_apply, smul_apply, zero_apply, smul_eq_mul, mul_zero, add_zero]

variable [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]

private lemma scalarRegularity_gradient (u : M → ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (c : ℝ) :
    gradient (fun y ↦ c * u y) = c • gradient u := by
  funext x
  simp only [gradient, scalarRegularity_mfderiv u hu, Pi.smul_apply]
  let e : TangentSpace model x ≃L[ℝ] StrongDual ℝ (TangentSpace model x) :=
    (InnerProductSpace.toDual ℝ (TangentSpace model x)).toContinuousLinearEquiv
  let du : StrongDual ℝ (TangentSpace model x) := mfderiv model 𝓘(ℝ, ℝ) u x
  change e.symm (c • du) = c • e.symm du
  exact e.symm.map_smul c du

variable [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

private lemma scalarRegularity_hessian (u : M → ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (c : ℝ) (x : M) :
    hessian (fun y ↦ c * u y) x = c • hessian u x := by
  let : IsContMDiffRiemannianBundle model 1 Plane (TangentSpace model : M → Type _) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let D := CovariantDerivative.leviCivitaConnection model M
  change D (gradient (fun y ↦ c * u y)) x = c • D (gradient u) x
  rw [scalarRegularity_gradient u hu]
  exact D.isCovariantDerivativeOnUniv.smul_const c
    ((gradient_contMDiff u hu).mdifferentiableAt (by simp))

private lemma scalarRegularity_preserves (u : M → ℝ)
    (hmorse : IsMorse u) (hreg : ZeroIsRegular u) (c : ℝ) (hc : c ≠ 0) :
    IsMorse (fun y ↦ c * u y) ∧ ZeroIsRegular (fun y ↦ c * u y) := by
  have hcrit : criticalSet (fun y ↦ c * u y) = criticalSet u := by
    ext x
    change mfderiv model 𝓘(ℝ, ℝ) (fun y ↦ c * u y) x = 0 ↔
      mfderiv model 𝓘(ℝ, ℝ) u x = 0
    rw [scalarRegularity_mfderiv u hmorse.1 c x]
    let du : StrongDual ℝ (TangentSpace model x) := mfderiv model 𝓘(ℝ, ℝ) u x
    change c • du = (0 : StrongDual ℝ (TangentSpace model x)) ↔ du = 0
    rw [smul_eq_zero]
    simp only [hc, false_or]
  constructor
  · refine ⟨(c • ContinuousLinearMap.id ℝ ℝ).contMDiff.comp hmorse.1, ?_⟩
    intro x hx
    have hxu : x ∈ criticalSet u := by rwa [hcrit] at hx
    rw [scalarRegularity_hessian u hmorse.1 c x]
    change Function.Bijective (fun v : TangentSpace model x ↦ c • hessian u x v)
    simpa only [Function.comp_def, LinearEquiv.smulOfNeZero_apply] using
      (LinearEquiv.smulOfNeZero ℝ (TangentSpace model x) c hc).bijective.comp
        (hmorse.2 x hxu)
  · intro x hx
    have hux : u x = 0 := (mul_eq_zero.mp hx).resolve_left hc
    rw [scalarRegularity_mfderiv u hmorse.1 c x]
    change Function.Surjective (fun v : TangentSpace model x ↦
      c • mfderiv model 𝓘(ℝ, ℝ) u x v)
    simpa only [Function.comp_def, LinearEquiv.smulOfNeZero_apply] using
      (LinearEquiv.smulOfNeZero ℝ (TangentSpace 𝓘(ℝ, ℝ) (u x)) c hc).surjective.comp
        (hreg x hux)

/-- Multiplication by any nonzero real scalar preserves and reflects the Morse
and regular-zero conditions, with the caller's exact smooth metric instance. -/
public theorem morse_regular_smul_iff (u : M → ℝ) (c : ℝ) (hc : c ≠ 0) :
    (IsMorse (fun x ↦ c * u x) ∧ ZeroIsRegular (fun x ↦ c * u x)) ↔
      (IsMorse u ∧ ZeroIsRegular u) := by
  constructor
  · rintro ⟨hmorse, hreg⟩
    have h := scalarRegularity_preserves (fun x ↦ c * u x) hmorse hreg c⁻¹
      (inv_ne_zero hc)
    simpa only [← mul_assoc, inv_mul_cancel₀ hc, one_mul] using h
  · rintro ⟨hmorse, hreg⟩
    exact scalarRegularity_preserves u hmorse hreg c hc

end CriticalPoint
