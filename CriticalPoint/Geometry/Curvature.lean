module

public import CriticalPoint.Geometry.ConnectionSmoothness
public import CriticalPoint.Geometry.LieBracket
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Tactic.Module

/-!
# Scalar tensoriality of the Levi-Civita curvature

`curvature X Y Z x` is the actual standard-sign expression
`∇_X∇_Y Z - ∇_Y∇_X Z - ∇_[X,Y] Z` at `x`, using the given Riemannian metric
and its Levi-Civita connection. The first two field arguments are the two
differentiation directions; the third is the field being differentiated.

`curvature_smul_right` proves that replacing `Z` by `f • Z` multiplies the
curvature value by `f x`. The scalar function and all three fields need be
smooth only at `x`. There is no global extension or neighborhood-C∞ assumption,
and no assumed curvature, connection regularity, or Bochner identity.

The inner Leibniz identity holds near the point because pointwise C∞ implies
eventual C¹. The actual covariant-derivative locality theorem permits its
substitution under the outer derivative. Smoothness of the involved sections
comes from `leviCivita_contMDiffAt` and `directional_contMDiffAt`. Expanding the
two outer derivatives cancels the cross terms, and the local scalar Lie-bracket
commutator cancels the remaining coefficient of `Z`.

This is a tensoriality prerequisite for the curvature/Bochner calculus used in
Gu–Yau, `critical-points.pdf`, §2. It does not yet bundle a pointwise curvature
tensor or assert the later metric symmetries. The construction and Leibniz
and locality laws are Mathlib's actual covariant-derivative APIs.
-/

@[expose] public section

open Bundle Filter Set VectorField
open scoped Manifold ContDiff Topology

noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

local instance curvatureMetricC1 : IsContMDiffRiemannianBundle model 1 Plane
    (fun x : M ↦ TangentSpace model x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

local notation "∇" => CovariantDerivative.leviCivitaConnection model M

/-- The standard-sign Levi-Civita curvature on three vector fields. -/
def curvature (X Y Z : ∀ y : M, TangentSpace model y) (x : M) : TangentSpace model x :=
  ∇ (fun y ↦ ∇ Z y (Y y)) x (X x) -
    ∇ (fun y ↦ ∇ Z y (X y)) x (Y x) - ∇ Z x (mlieBracket model X Y x)

private lemma leviCivita_smul_apply
    (f : M → ℝ) (Z : ∀ y : M, TangentSpace model y) {x : M}
    (hf : MDifferentiableAt model 𝓘(ℝ, ℝ) f x)
    (hZ : MDifferentiableAt model model.tangent (fun y ↦ (Z y : TangentBundle model M)) x)
    (v : TangentSpace model x) :
    ∇ (fun y ↦ f y • Z y) x v = f x • ∇ Z x v + mvfderiv model f x v • Z x := by
  have h := (∇).isCovariantDerivativeOnUniv.leibniz hZ hf
  simpa only [Pi.smul_def', add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply] using
    congrArg (fun A : TangentSpace model x →L[ℝ] TangentSpace model x ↦ A v) h

private lemma leviCivita_smul_twice
    (Y Z : ∀ y : M, TangentSpace model y) (f : M → ℝ) {x : M}
    (hf : ContMDiffAt model 𝓘(ℝ, ℝ) ∞ f x)
    (hY : ContMDiffAt model model.tangent ∞ (fun y ↦ (Y y : TangentBundle model M)) x)
    (hZ : ContMDiffAt model model.tangent ∞ (fun y ↦ (Z y : TangentBundle model M)) x)
    (v : TangentSpace model x) :
    ∇ (fun y ↦ ∇ (fun z ↦ f z • Z z) y (Y y)) x v =
      f x • ∇ (fun y ↦ ∇ Z y (Y y)) x v +
        mvfderiv model f x v • ∇ Z x (Y x) +
        mvfderiv model f x (Y x) • ∇ Z x v +
        mvfderiv model (fun y ↦ mvfderiv model f y (Y y)) x v • Z x := by
  let A : ∀ y : M, TangentSpace model y := fun y ↦ ∇ Z y (Y y)
  let g : M → ℝ := fun y ↦ mvfderiv model f y (Y y)
  have hA := leviCivita_contMDiffAt Y Z hY hZ
  have hg := directional_contMDiffAt hf hY
  have hF := hf.smul_section hA
  have hG := hg.smul_section hZ
  have hsum := hF.add_section hG
  have hleft := leviCivita_contMDiffAt Y (fun y ↦ f y • Z y) hY (hf.smul_section hZ)
  -- Nearby Leibniz needs only C¹, not eventual C∞.
  have hf₁ : ∀ᶠ y in 𝓝 x, ContMDiffAt model 𝓘(ℝ, ℝ) 1 f y :=
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp (hf.of_le (by simp))
  have hZ₁ : ∀ᶠ y in 𝓝 x, ContMDiffAt model model.tangent 1
      (fun z ↦ (Z z : TangentBundle model M)) y :=
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp (hZ.of_le (by simp))
  have he : ∀ᶠ y in 𝓝 x,
      ∇ (fun z ↦ f z • Z z) y (Y y) = f y • A y + g y • Z y := by
    filter_upwards [hf₁, hZ₁] with y hfy hZy
    exact leviCivita_smul_apply f Z (hfy.mdifferentiableAt one_ne_zero)
      (hZy.mdifferentiableAt one_ne_zero) (Y y)
  have heq := (∇).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (hleft.mdifferentiableAt (by simp)) (hsum.mdifferentiableAt (by simp)) (by simp) he
  rw [heq, (∇).isCovariantDerivativeOnUniv.add
    (hF.mdifferentiableAt (by simp)) (hG.mdifferentiableAt (by simp))]
  simp only [add_apply, Pi.smul_def']
  rw [leviCivita_smul_apply f A (hf.mdifferentiableAt (by simp))
      (hA.mdifferentiableAt (by simp)) v,
    leviCivita_smul_apply g Z (hg.mdifferentiableAt (by simp))
      (hZ.mdifferentiableAt (by simp)) v]
  dsimp only [A, g]
  abel

/-- Scalar tensoriality in the third field, with all regularity hypotheses local at `x`. -/
theorem curvature_smul_right
    (X Y Z : ∀ y : M, TangentSpace model y) (f : M → ℝ) {x : M}
    (hf : ContMDiffAt model 𝓘(ℝ, ℝ) ∞ f x)
    (hX : ContMDiffAt model model.tangent ∞ (fun y ↦ (X y : TangentBundle model M)) x)
    (hY : ContMDiffAt model model.tangent ∞ (fun y ↦ (Y y : TangentBundle model M)) x)
    (hZ : ContMDiffAt model model.tangent ∞ (fun y ↦ (Z y : TangentBundle model M)) x) :
    curvature X Y (fun y ↦ f y • Z y) x = f x • curvature X Y Z x := by
  unfold curvature
  rw [leviCivita_smul_twice Y Z f hf hY hZ (X x),
    leviCivita_smul_twice X Z f hf hX hZ (Y x),
    leviCivita_smul_apply f Z (hf.mdifferentiableAt (by simp))
      (hZ.mdifferentiableAt (by simp)) (mlieBracket model X Y x),
    mvfderiv_mlieBracketAt hf hX hY]
  module

end CriticalPoint
