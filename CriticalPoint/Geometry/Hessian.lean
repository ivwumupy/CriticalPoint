module

public import CriticalPoint.Geometry.Gradient
public import CriticalPoint.Geometry.LieBracket

/-!
# Symmetry of the Riemannian Hessian

For a smooth real function, the Hessian defined using the actual Levi-Civita
connection is self-adjoint with respect to the given Riemannian metric.
There is no eigenfunction assumption and no extra symmetry hypothesis.

Metric duality identifies pairing with the gradient with directional
differentiation. Apply metric compatibility to the gradient and each of two
smooth local vector fields. Subtract the identities: the difference of the
second directional derivatives is the Lie bracket acting on the function,
while zero torsion identifies the difference of the connection terms with
that same bracket. They cancel. Smooth local extensions of arbitrary tangent
vectors then give the pointwise result.

This justifies the self-adjoint endomorphism used in Gu–Yau,
`critical-points.pdf`, §2.1, before the two-dimensional Cayley–Hamilton
calculation. The geometric input is Mathlib's metric-compatible, torsion-free
Levi-Civita connection; the scalar commutator is proved in `Geometry.LieBracket`.
-/

@[expose] public section

open Bundle VectorField
open scoped Manifold ContDiff

namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

local instance hessianMetricC1 : IsContMDiffRiemannianBundle model 1 Plane
    (fun x : M ↦ TangentSpace model x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

omit [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private lemma gradient_inner (u : M → ℝ) (x : M) (v : TangentSpace model x) :
    inner ℝ (gradient u x) v = mvfderiv model u x v := by
  exact InnerProductSpace.toDual_symm_apply

private lemma hessian_inner_fields (u : M → ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u)
    (X Y : ∀ y : M, TangentSpace model y) (x : M)
    (hX : ContMDiffAt model model.tangent ∞ (fun y ↦ (X y : TangentBundle model M)) x)
    (hY : ContMDiffAt model model.tangent ∞ (fun y ↦ (Y y : TangentBundle model M)) x) :
    inner ℝ (hessian u x (X x)) (Y x) = inner ℝ (X x) (hessian u x (Y x)) := by
  have hg := (gradient_contMDiff u hu x).mdifferentiableAt (by simp)
  have hx := hX.mdifferentiableAt (by simp)
  have hy := hY.mdifferentiableAt (by simp)
  have hm := CovariantDerivative.isMetricCompatible_leviCivitaConnection model (M := M)
  have hXY := hm.mvfderiv_inner_eq X hg hy
  have hYX := hm.mvfderiv_inner_eq Y hg hx
  simp_rw [gradient_inner] at hXY hYX
  have ht := (CovariantDerivative.torsion_eq_zero_iff
    (CovariantDerivative.leviCivitaConnection model M)).mp
      (CovariantDerivative.torsion_leviCivitaConnection_eq_zero model (M := M)) hx hy
  have hdu := congrArg (mvfderiv model u x) ht
  rw [map_sub] at hdu
  have hc := mvfderiv_mlieBracket hu hX hY
  change inner ℝ (CovariantDerivative.leviCivitaConnection model M (gradient u) x (X x))
    (Y x) = inner ℝ (X x)
      (CovariantDerivative.leviCivitaConnection model M (gradient u) x (Y x))
  rw [← real_inner_comm (X x)]
  linarith

/-- The Levi-Civita Hessian of a smooth real function is self-adjoint. -/
theorem hessian_inner_comm (u : M → ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u)
    (x : M) (v w : TangentSpace model x) :
    inner ℝ (hessian u x v) w = inner ℝ v (hessian u x w) := by
  have h := hessian_inner_fields u hu (FiberBundle.extend Plane v)
    (FiberBundle.extend Plane w) x
    (FiberBundle.contMDiffAt_extend model Plane v) (FiberBundle.contMDiffAt_extend model Plane w)
  simpa only [FiberBundle.extend_apply_self] using h

end CriticalPoint
