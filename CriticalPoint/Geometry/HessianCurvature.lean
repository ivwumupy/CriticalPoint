module

public import CriticalPoint.Geometry.HessianSmoothness
public import CriticalPoint.Geometry.EndomorphismDerivative
public import CriticalPoint.Geometry.Curvature
import Mathlib.Tactic.Abel

/-!
# The Hessian derivative commutator

For a globally smooth real function `u` and fields `X,Y` smooth only at the
base point, `hessianDerivative_comm` identifies the antisymmetrized covariant
derivative of the actual Hessian with `curvature X Y (gradient u)`.
The differentiation direction is the first tangent argument of
`endomorphismDerivative`; the Hessian's vector argument is the second.
All constructions retain the given Riemannian metric and its Levi-Civita
connection.

The actual Hessian is a smooth Hom-bundle section by `hessian_contMDiff`.
Consequently `endomorphismDerivative_apply` evaluates its derivative on both
test fields. Expanding these two formulas leaves the second covariant
derivatives of the gradient and the correction
`H(∇_X Y - ∇_Y X)`. Zero torsion identifies the correction with `H([X,Y])`,
which is precisely the bracket term in the standard-sign curvature.

This is a commutation prerequisite for the curvature/Bochner calculation in
Gu–Yau, `critical-points.pdf`, §2. There is no eigenvalue hypothesis or assumed
Bochner, curvature-tensor, or Hessian-derivative identity. The inputs are the
proved Hom smoothness and endomorphism-derivative evaluation rule, the actual
Hessian definition, and Mathlib's torsion-free Levi-Civita theorem.
-/

@[expose] public section

open Bundle VectorField
open scoped Manifold ContDiff

noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

local instance hessianCurvatureMetricC1 : IsContMDiffRiemannianBundle model 1 Plane
    (fun x : M ↦ TangentSpace model x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

local notation "∇" => CovariantDerivative.leviCivitaConnection model M

/-- Antisymmetrizing the actual Hessian derivative gives curvature acting on the gradient. -/
theorem hessianDerivative_comm (u : M → ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u)
    (X Y : ∀ y : M, TangentSpace model y) {x : M}
    (hX : ContMDiffAt model model.tangent ∞ (fun y ↦ (X y : TangentBundle model M)) x)
    (hY : ContMDiffAt model model.tangent ∞ (fun y ↦ (Y y : TangentBundle model M)) x) :
    endomorphismDerivative (hessian u) x (X x) (Y x) -
        endomorphismDerivative (hessian u) x (Y x) (X x) =
      curvature X Y (gradient u) x := by
  have hH := (hessian_contMDiff u hu x).mdifferentiableAt (by simp)
  have hx := hX.mdifferentiableAt (by simp)
  have hy := hY.mdifferentiableAt (by simp)
  have ht := (CovariantDerivative.torsion_eq_zero_iff (∇)).mp
    (CovariantDerivative.torsion_leviCivitaConnection_eq_zero model (M := M)) hx hy
  rw [endomorphismDerivative_apply (hessian u) hH Y hy (X x),
    endomorphismDerivative_apply (hessian u) hH X hx (Y x)]
  simp only [hessian, curvature]
  rw [← ht, map_sub]
  abel

end CriticalPoint
