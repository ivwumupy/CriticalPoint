module

public import CriticalPoint.Geometry.KillingDerivative
public import CriticalPoint.Geometry.EndomorphismDivergence
import Mathlib.Tactic.Ring

/-!
# Divergence of a local Killing field's connection endomorphism

The canonical endomorphism divergence contracts the derivative direction with
its output. For an actual local Killing field X this contraction of ∇X is
`+K • X`, in the caller's original smooth Riemannian metric. Only the existing
Killing equation on an open set is required; no global smoothness, normal frame,
replacement metric, or divergence identity is assumed.

Use the proved actual second-order Killing equation
`D(∇X)(v)w = K • (inner X w • v - inner v w • X)`.
For fixed w this is an identity endomorphism minus a rank-one endomorphism.
Their traces are `2 * inner X w` and `inner w X`, respectively. The actual
metric-Riesz trace pairing therefore gives the positive curvature multiple.
The distinct contraction `∑ i, D(∇X)(eᵢ)eᵢ` has the opposite sign and is not
used in the definition of endomorphismDivergence.

Source: the contraction of the finite-type Killing equation, Beig–Chruściel–
Schoen, KIDs are non-generic, equation (4.2), with the project's positive Gauss
convention. This is a prerequisite for Killing–Laplacian commutation in the
no-local-Killing input to Gu–Yau, Theorem 1.2, not curvature-invariant
preservation or genericity itself.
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

local instance killingDivergenceMetricC1 : IsContMDiffRiemannianBundle model 1 Plane
    (fun x : M ↦ TangentSpace model x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

local notation "∇" => CovariantDerivative.leviCivitaConnection model M

/-- The canonical derivative/output divergence of the connection endomorphism
of an actual local Killing field is the positive Gaussian-curvature multiple. -/
theorem endomorphismDivergence_leviCivita_of_isKillingOn
    (X : ∀ y : M, TangentSpace model y) {U : Set M} (hU : IsOpen U)
    (hKill : IsKillingOn X U) {x : M} (hx : x ∈ U) :
    endomorphismDivergence (fun y ↦ ∇ X y) x = gaussianCurvature x • X x := by
  apply ext_inner_right ℝ
  intro w
  have hmaps :
      ((endomorphismDerivative (fun y ↦ ∇ X y) x).flip w).toLinearMap =
        gaussianCurvature x •
          (inner ℝ (X x) w •
              (LinearMap.id : TangentSpace model x →ₗ[ℝ] TangentSpace model x) -
            (innerSL ℝ w).toLinearMap.smulRight (X x)) := by
    ext v
    simpa only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      LinearMap.smulRight_apply, coe_coe, flip_apply, innerSL_apply_apply,
      real_inner_comm w v] using
      endomorphismDerivative_leviCivita_of_isKillingOn X hU hKill hx v w
  have hdim : Module.finrank ℝ (TangentSpace model x) = 2 := by
    change Module.finrank ℝ Plane = 2
    simp [Plane]
  rw [inner_endomorphismDivergence, hmaps, map_smul, map_sub, map_smul,
    LinearMap.trace_id, LinearMap.trace_smulRight, hdim]
  simp only [Nat.cast_ofNat, smul_eq_mul, coe_coe, innerSL_apply_apply,
    real_inner_smul_left]
  rw [real_inner_comm w (X x)]
  ring

end CriticalPoint
