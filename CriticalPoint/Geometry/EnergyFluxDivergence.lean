module

public import CriticalPoint.Geometry.EnergyLaplacian
public import CriticalPoint.Geometry.EnergyPairing
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Actual energy-flux divergence away from critical points

For an actual eigenfunction, let `E = ‖gradient u‖² + lam * u²` and
`a = ‖gradient u‖²`. The vector field `energyFlux u lam = a⁻¹ • gradient E`
has actual Levi-Civita trace divergence `2 * gaussianCurvature` at each point
outside the actual critical set. The field uses the ordinary totalized scalar
inverse, but no smoothness or divergence assertion is made at critical points.
All norms, gradients, the connection, and the trace are the original ones.
There is no positive-parameter, Morse, regular-zero, positive-energy, volume,
or global absence-of-critical-points hypothesis.

The zero-parameter energy gives smoothness of `a` even at its zeros. At the
chosen noncritical point, metric duality gives `a ≠ 0`; native point-local
inverse smoothness and smoothness of the energy gradient supply the genuine
connection Leibniz hypotheses. Taking the connection's trace produces
`a⁻¹ * laplacian E + D(a⁻¹)(gradient E)`. Scalar differentiation of inversion
and Riesz duality turn the second term into `-a⁻² * <gradient E, gradient a>`.
The proved energy pairing is `-4 * det(H) * a`, while the actual energy
Laplacian is `2 * K * a - 4 * det(H)`. The determinant terms therefore cancel.

Source: Gu–Yau, `critical-points.pdf`, Proposition 2.1, Eq. (2.2), using
Eqs. (2.4)–(2.5). This is the classical nonsingular flux identity, not a
boundary, distributional-delta, or integrated weighted-flux theorem.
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

/-- The actual energy flux, with the scalar inverse totalized at critical points. -/
def energyFlux (u : M → ℝ) (lam : ℝ) (x : M) : TangentSpace model x :=
  (‖gradient u x‖ ^ 2)⁻¹ • gradient (fun y ↦ energy lam (u y) (gradient u y)) x

local instance energyFluxDivergenceMetricC1 : IsContMDiffRiemannianBundle model 1 Plane
    (fun x : M ↦ TangentSpace model x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

local notation "∇" => CovariantDerivative.leviCivitaConnection model M

/-- The actual energy-flux divergence equals twice Gaussian curvature at every
noncritical point of an actual eigenfunction, without positivity hypotheses. -/
theorem trace_leviCivita_energyFlux
    (u : M → ℝ) (lam : ℝ) (hu : IsEigenfunction u lam) (x : M)
    (hx : x ∉ criticalSet u) :
    LinearMap.trace ℝ (TangentSpace model x) (∇ (energyFlux u lam) x).toLinearMap =
      2 * gaussianCurvature x := by
  let E : M → ℝ := fun y ↦ energy lam (u y) (gradient u y)
  let a : M → ℝ := fun y ↦ ‖gradient u y‖ ^ 2
  have hg : gradient u x ≠ 0 := by
    intro h
    exact hx ((gradient_eq_zero_iff u x).mp h)
  have hn : ‖gradient u x‖ ≠ 0 := norm_ne_zero_iff.mpr hg
  have ha : a x ≠ 0 := pow_ne_zero 2 hn
  have hE : ContMDiff model 𝓘(ℝ, ℝ) ∞ E := energy_contMDiff u hu.1 lam
  have hA : ContMDiff model 𝓘(ℝ, ℝ) ∞ a := by
    simpa only [a, energy, zero_mul, add_zero] using energy_contMDiff u hu.1 0
  have hda := (hA x).mdifferentiableAt (by simp)
  have hdg := (gradient_contMDiff E hE x).mdifferentiableAt (by simp)
  have hdinv := ((hA x).inv₀ ha).mdifferentiableAt (by simp)
  have hLC : ∇ (energyFlux u lam) x =
      (a x)⁻¹ • hessian E x +
        (mvfderiv model (fun y ↦ (a y)⁻¹) x).smulRight (gradient E x) :=
    (∇).isCovariantDerivativeOnUniv.leibniz hdg hdinv
  have hdinv_apply : mvfderiv model (fun y ↦ (a y)⁻¹) x (gradient E x) =
      -((a x)⁻¹)^2 * mvfderiv model a x (gradient E x) := by
    change mvfderiv model ((fun t : ℝ ↦ t⁻¹) ∘ a) x (gradient E x) = _
    rw [mvfderiv_comp x (hasDerivAt_inv ha).differentiableAt.mdifferentiableAt hda]
    simp only [ContinuousLinearMap.comp_apply, mvfderiv_eq_fderiv]
    change fderiv ℝ (fun t : ℝ ↦ t⁻¹) (a x) (mvfderiv model a x (gradient E x)) = _
    rw [(hasDerivAt_inv ha).hasFDerivAt.fderiv]
    change mvfderiv model a x (gradient E x) * (-((a x)^2)⁻¹) = _
    simp only [inv_pow]
    ring
  have hpair : mvfderiv model a x (gradient E x) =
      -4 * LinearMap.det ((hessian u x).toLinearMap) * a x := by
    have hdual : inner ℝ (gradient a x) (gradient E x) =
        mvfderiv model a x (gradient E x) := InnerProductSpace.toDual_symm_apply
    rw [← hdual, real_inner_comm (gradient E x) (gradient a x)]
    exact energy_gradient_pairing u lam hu x
  have hLap : laplacian E x =
      2 * gaussianCurvature x * a x - 4 * LinearMap.det ((hessian u x).toLinearMap) :=
    laplacian_energy_of_isEigenfunction u lam hu x
  rw [hLC]
  change LinearMap.trace ℝ (TangentSpace model x)
      ((a x)⁻¹ • (hessian E x).toLinearMap +
        (mvfderiv model (fun y ↦ (a y)⁻¹) x).toLinearMap.smulRight (gradient E x)) = _
  rw [map_add, map_smul, LinearMap.trace_smulRight]
  change (a x)⁻¹ * laplacian E x +
    mvfderiv model (fun y ↦ (a y)⁻¹) x (gradient E x) = 2 * gaussianCurvature x
  rw [hdinv_apply, hpair, hLap]
  field_simp [ha, hn]
  ring

end CriticalPoint
