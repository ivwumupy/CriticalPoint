module

public import CriticalPoint.Geometry.GaussianCurvature
import CriticalPoint.Geometry.CurvatureMetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Scalar derivative pairings for actual Levi-Civita curvature

Pairing the actual standard-sign curvature with a fourth locally smooth field
can be written using only scalar derivatives of connection pairings and
quadratic connection terms. All four fields need be smooth only at the chosen
point. The original smooth metric, Levi-Civita connection, curvature, and scalar
manifold derivative are retained; no coordinate, parallel-frame, or prescribed
connection-coefficient identity is assumed.

Metric compatibility moves each of the two outer covariant derivatives onto a
scalar inner product. The actual curvature definition supplies the Lie-bracket
term. For two commuting fields the actual torsion-free law gives the needed
connection symmetry, and the actual Gauss form identifies the curvature pairing
with Gaussian curvature times their Gram determinant. There is no assumption
that the fields are orthonormal or linearly independent.

This scalar reduction supports the actual lower-Christoffel coordinate formula
without differentiating vector-valued coordinate expansions. Source: Mathlib's
Levi-Civita metric compatibility and the project's standard-sign curvature/Gauss
identities used in the Gu–Yau surface development.
-/

open Bundle
open scoped Manifold ContDiff

noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

attribute [local instance] curvatureMetricC1

local notation "∇" => CovariantDerivative.leviCivitaConnection model M

/-- Metric compatibility expresses the actual curvature pairing using scalar
first derivatives of connection pairings and quadratic connection terms. -/
public theorem curvature_inner_eq_derivative_pairings
    (X Y Z W : ∀ y : M, TangentSpace model y) {x : M}
    (hX : ContMDiffAt model model.tangent ∞ (fun y ↦ (X y : TangentBundle model M)) x)
    (hY : ContMDiffAt model model.tangent ∞ (fun y ↦ (Y y : TangentBundle model M)) x)
    (hZ : ContMDiffAt model model.tangent ∞ (fun y ↦ (Z y : TangentBundle model M)) x)
    (hW : ContMDiffAt model model.tangent ∞ (fun y ↦ (W y : TangentBundle model M)) x) :
    inner ℝ (curvature X Y Z x) (W x) =
      mvfderiv model (fun y ↦ inner ℝ (∇ Z y (Y y)) (W y)) x (X x) -
      mvfderiv model (fun y ↦ inner ℝ (∇ Z y (X y)) (W y)) x (Y x) -
      inner ℝ (∇ Z x (Y x)) (∇ W x (X x)) +
      inner ℝ (∇ Z x (X x)) (∇ W x (Y x)) -
      inner ℝ (∇ Z x (VectorField.mlieBracket model X Y x)) (W x) := by
  have hm := CovariantDerivative.isMetricCompatible_leviCivitaConnection model (M := M)
  have hYZ := leviCivita_contMDiffAt Y Z hY hZ
  have hXZ := leviCivita_contMDiffAt X Z hX hZ
  have h1 := hm.mvfderiv_inner_eq X
    (hYZ.mdifferentiableAt (by simp)) (hW.mdifferentiableAt (by simp))
  have h2 := hm.mvfderiv_inner_eq Y
    (hXZ.mdifferentiableAt (by simp)) (hW.mdifferentiableAt (by simp))
  simp only [curvature, inner_sub_left]
  linarith

/-- For actual locally smooth commuting fields, Gaussian curvature times their
Gram determinant is a scalar derivative expression. Connection symmetry is
derived from Levi-Civita torsion-freeness, not imposed as a separate premise. -/
public theorem gaussianCurvature_pairing_coordinate_reduction
    (X Y : ∀ y : M, TangentSpace model y) {x : M}
    (hX : ContMDiffAt model model.tangent ∞ (fun y ↦ (X y : TangentBundle model M)) x)
    (hY : ContMDiffAt model model.tangent ∞ (fun y ↦ (Y y : TangentBundle model M)) x)
    (hbr : VectorField.mlieBracket model X Y x = 0) :
    gaussianCurvature x *
        (inner ℝ (X x) (X x) * inner ℝ (Y x) (Y x) - inner ℝ (X x) (Y x) ^ 2) =
      mvfderiv model (fun y ↦ inner ℝ (∇ Y y (Y y)) (X y)) x (X x) -
      mvfderiv model (fun y ↦ inner ℝ (∇ Y y (X y)) (X y)) x (Y x) +
      inner ℝ (∇ Y x (X x)) (∇ Y x (X x)) -
      inner ℝ (∇ Y x (Y x)) (∇ X x (X x)) := by
  have ht := (CovariantDerivative.torsion_eq_zero_iff (∇)).mp
    (CovariantDerivative.torsion_leviCivitaConnection_eq_zero model (M := M))
    (hX.mdifferentiableAt (by simp)) (hY.mdifferentiableAt (by simp))
  rw [hbr] at ht
  have hsymm : ∇ X x (Y x) = ∇ Y x (X x) := (sub_eq_zero.mp ht).symm
  have h := curvature_inner_eq_derivative_pairings X Y Y X hX hY hY hX
  rw [← curvatureTensor_apply X Y Y hX hY hY, curvatureTensor_eq_gauss_form] at h
  rw [hbr, map_zero, inner_zero_left, hsymm] at h
  simp only [real_inner_smul_left, inner_sub_left] at h
  rw [real_inner_comm (X x) (Y x)] at h
  linear_combination h

end CriticalPoint
