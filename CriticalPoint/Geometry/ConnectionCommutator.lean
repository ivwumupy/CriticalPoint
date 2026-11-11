module

public import CriticalPoint.Geometry.HessianSmoothness
public import CriticalPoint.Geometry.EndomorphismDerivative
public import CriticalPoint.Geometry.Curvature
import Mathlib.Tactic.Abel

/-!
# The local covariant-derivative commutator

For actual tangent fields `X,Y,Z` smooth only at `x`, the antisymmetrized
endomorphism derivative of `A(y) = ∇X y` is `curvature Y Z X x`. The first
endomorphism-derivative argument is the differentiation direction; the second
is the vector on which the resulting endomorphism acts. The metric, tangent
norms and Levi-Civita connection are exactly those supplied by the ambient
Riemannian bundle.

Local Hom regularity of `∇X` follows from `leviCivita_hom_contMDiffAt`, whose
proof tests the Hom coordinates on local smooth fields and uses only germ
identities on eventual C¹ neighborhoods. The actual
`endomorphismDerivative_apply` product rule then expands both terms. Zero
torsion changes `∇_Y Z - ∇_Z Y` into `[Y,Z]`, leaving the standard-sign
curvature definition. No neighborhood of simultaneous C∞ regularity, global
smooth extension, supplied commutator law, or assumed curvature tensor is used.

This is the general connection identity underlying the Hessian commutator in
Gu–Yau, `critical-points.pdf`, §2, and a prerequisite for later finite-type
Killing equations and invariant-preservation arguments. Those later results
are not asserted here. The proof uses the genuine Hom regularity and product
rule, not the already specialized Hessian-commutator theorem.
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

local instance connectionCommutatorMetricC1 : IsContMDiffRiemannianBundle model 1 Plane
    (fun x : M ↦ TangentSpace model x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

local notation "∇" => CovariantDerivative.leviCivitaConnection model M

/-- The antisymmetrized derivative of the actual connection endomorphism of a
field smooth only at the point is the standard-sign curvature on that field. -/
theorem endomorphismDerivative_leviCivita_comm
    (X Y Z : ∀ y : M, TangentSpace model y) {x : M}
    (hX : ContMDiffAt model model.tangent ∞ (fun y ↦ (X y : TangentBundle model M)) x)
    (hY : ContMDiffAt model model.tangent ∞ (fun y ↦ (Y y : TangentBundle model M)) x)
    (hZ : ContMDiffAt model model.tangent ∞ (fun y ↦ (Z y : TangentBundle model M)) x) :
    endomorphismDerivative (fun y ↦ ∇ X y) x (Y x) (Z x) -
        endomorphismDerivative (fun y ↦ ∇ X y) x (Z x) (Y x) =
      curvature Y Z X x := by
  have hA := (leviCivita_hom_contMDiffAt X hX).mdifferentiableAt (by simp)
  have hy := hY.mdifferentiableAt (by simp)
  have hz := hZ.mdifferentiableAt (by simp)
  have ht := (CovariantDerivative.torsion_eq_zero_iff (∇)).mp
    (CovariantDerivative.torsion_leviCivitaConnection_eq_zero model (M := M)) hy hz
  rw [endomorphismDerivative_apply (fun y ↦ ∇ X y) hA Z hz (Y x),
    endomorphismDerivative_apply (fun y ↦ ∇ X y) hA Y hy (Z x)]
  simp only [curvature]
  rw [← ht, map_sub]
  abel

end CriticalPoint
