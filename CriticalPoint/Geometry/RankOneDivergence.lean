module

public import CriticalPoint.Geometry.EndomorphismDivergence
import CriticalPoint.Geometry.RankOneDerivative

/-!
# Divergence of a locally represented rank-one endomorphism

For an endomorphism field locally represented by `Q z = inner n z • n`,
`endomorphismDivergence_rankOne` computes the actual canonical divergence as
`trace (∇n) • n + ∇_n n`. The endomorphism and section need be genuinely
bundle differentiable only at the evaluation point, and their representation
is required only eventually near that point. No unit-length, frame, or
assumed divergence balance is used.

Pair the canonical divergence with an arbitrary tangent vector. The proved
actual rank-one derivative writes its fixed-input operator as a rank-one
linear map plus a scalar multiple of `∇n`. Algebraic trace evaluates the
rank-one term by `trace (f.smulRight n) = f n`; exact metric duality then gives
the vector identity. This preserves the derivative/output contraction of
`endomorphismDivergence` and uses no basis or replacement metric.

This is the rank-one divergence expansion used in Gu–Yau,
`critical-points.pdf`, §5.3, Proposition 5.5. The differential balances of
the limit, geodesic/frame equations, and Killing assembly remain separate
results; they are not additional hypotheses or conclusions here.
-/

@[expose] public section

open Bundle Filter
open scoped Manifold ContDiff Topology

noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

local instance rankOneDivergenceMetricC1 : IsContMDiffRiemannianBundle model 1 Plane
    (fun x : M ↦ TangentSpace model x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

local notation "∇" => CovariantDerivative.leviCivitaConnection model M

/-- The canonical divergence of a local rank-one endomorphism, without a unit premise. -/
theorem endomorphismDivergence_rankOne
    (Q : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y)
    (n : ∀ y : M, TangentSpace model y) {x : M}
    (hQ : MDifferentiableAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane))
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y (Q y)) x)
    (hn : MDifferentiableAt model model.tangent (fun y ↦ (n y : TangentBundle model M)) x)
    (hrep : ∀ᶠ y in 𝓝 x, ∀ z, Q y z = inner ℝ (n y) z • n y) :
    endomorphismDivergence Q x =
      LinearMap.trace ℝ (TangentSpace model x) (∇ n x).toLinearMap • n x +
        ∇ n x (n x) := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_endomorphismDivergence, inner_add_left, real_inner_smul_left]
  let D := ∇ n x
  have he : ((endomorphismDerivative Q x).flip v).toLinearMap =
      ((innerSL ℝ v).toLinearMap.comp D.toLinearMap).smulRight (n x) +
        inner ℝ (n x) v • D.toLinearMap := by
    ext X
    change endomorphismDerivative Q x X v =
      inner ℝ v (D X) • n x + inner ℝ (n x) v • D X
    rw [real_inner_comm (D X) v]
    exact endomorphismDerivative_rankOne Q n hQ hn hrep X v
  rw [he, map_add, LinearMap.trace_smulRight, map_smul]
  change inner ℝ v (D (n x)) + inner ℝ (n x) v *
      LinearMap.trace ℝ (TangentSpace model x) D.toLinearMap =
    LinearMap.trace ℝ (TangentSpace model x) D.toLinearMap * inner ℝ (n x) v +
      inner ℝ (D (n x)) v
  rw [real_inner_comm (D (n x)) v, mul_comm (inner ℝ (n x) v)]
  exact add_comm _ _

end CriticalPoint
