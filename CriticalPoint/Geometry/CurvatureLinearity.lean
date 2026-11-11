module

public import CriticalPoint.Geometry.Curvature
import Mathlib.Tactic.Module

/-!
# Scalar tensoriality in the two curvature directions

The actual standard-sign Levi-Civita curvature is antisymmetric in its two
field directions. Multiplying either direction field by a scalar function
multiplies the value at x by that scalar's value at x. For the scalar laws,
all fields and the scalar need only be C∞ at x; no global regularity is used.
Antisymmetry itself follows directly from the definition and holds without
field regularity hypotheses.

For the first direction, connection linearity handles the outer direction.
The inner directional field is f times ∇_X Z. Its Leibniz term involving df
cancels exactly with the scalar Lie-bracket product rule. Antisymmetry gives
the second direction law. These are curvature prerequisites for the Bochner
calculus in Gu–Yau, `critical-points.pdf`, §2. They do not package a pointwise
curvature tensor or use the merely differentiable-input TensorialAt interface
for a second-order expression. The actual metric and connection are unchanged.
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

local instance curvatureLinearityMetricC1 : IsContMDiffRiemannianBundle model 1 Plane
    (fun x : M ↦ TangentSpace model x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
local notation "∇" => CovariantDerivative.leviCivitaConnection model M

/-- Standard-sign curvature is antisymmetric in its two direction fields. -/
theorem curvature_swap (X Y Z : ∀ y : M, TangentSpace model y) (x : M) :
    curvature X Y Z x = -curvature Y X Z x := by
  unfold curvature
  rw [mlieBracket_swap_apply (V := X) (W := Y)]
  simp only [map_neg]
  abel

/-- Scalar tensoriality in the first curvature direction, for locally smooth fields. -/
theorem curvature_smul_left
    (X Y Z : ∀ y : M, TangentSpace model y) (f : M → ℝ) {x : M}
    (hf : ContMDiffAt model 𝓘(ℝ, ℝ) ∞ f x)
    (hX : ContMDiffAt model model.tangent ∞ (fun y ↦ (X y : TangentBundle model M)) x)
    (_hY : ContMDiffAt model model.tangent ∞ (fun y ↦ (Y y : TangentBundle model M)) x)
    (hZ : ContMDiffAt model model.tangent ∞ (fun y ↦ (Z y : TangentBundle model M)) x) :
    curvature (fun y ↦ f y • X y) Y Z x = f x • curvature X Y Z x := by
  let A : ∀ y : M, TangentSpace model y := fun y ↦ ∇ Z y (X y)
  have hA := leviCivita_contMDiffAt X Z hX hZ
  have he : (fun y ↦ ∇ Z y (f y • X y)) = f • A := by
    funext y
    simp only [A, Pi.smul_apply', map_smul]
  have hb := mlieBracket_smul_left (I := model) (V := X) (W := Y)
    (hf.mdifferentiableAt (by simp)) (hX.mdifferentiableAt (by simp))
  simp only [Pi.smul_def'] at hb
  unfold curvature
  rw [he, (∇).isCovariantDerivativeOnUniv.leibniz
    (hA.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp)), hb]
  simp only [map_smul, map_add, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply]
  module

/-- Scalar tensoriality in the second curvature direction. -/
theorem curvature_smul_middle
    (X Y Z : ∀ y : M, TangentSpace model y) (f : M → ℝ) {x : M}
    (hf : ContMDiffAt model 𝓘(ℝ, ℝ) ∞ f x)
    (hX : ContMDiffAt model model.tangent ∞ (fun y ↦ (X y : TangentBundle model M)) x)
    (hY : ContMDiffAt model model.tangent ∞ (fun y ↦ (Y y : TangentBundle model M)) x)
    (hZ : ContMDiffAt model model.tangent ∞ (fun y ↦ (Z y : TangentBundle model M)) x) :
    curvature X (fun y ↦ f y • Y y) Z x = f x • curvature X Y Z x := by
  rw [curvature_swap X (fun y ↦ f y • Y y) Z x,
    curvature_smul_left Y X Z f hf hY hX hZ, curvature_swap Y X Z x]
  simp only [smul_neg, neg_neg]

end CriticalPoint
