module

public import CriticalPoint.Geometry.Curvature
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Metric skewness of the Levi-Civita curvature

`curvature_inner_skew` proves
`⟪R(X,Y)Z, W⟫ = -⟪Z, R(X,Y)W⟫` for the actual standard-sign curvature
from `Curvature`. All four fields need be smooth only at the point, and the
metric and Levi-Civita connection are the unchanged ambient ones.

Metric compatibility first identifies `Y⟪Z,W⟫` near the point. This needs only
eventual C¹ of `Z` and `W`, which follows from their pointwise C∞ regularity.
Scalar derivative locality permits differentiating that identity along `X`.
Smoothness of the differentiated sections comes from
`leviCivita_contMDiffAt`, so metric compatibility expands both resulting
pairings. Swapping `X` and `Y` cancels the mixed pairings; applying the local
scalar Lie-bracket commutator to `⟪Z,W⟫` then gives the curvature identity.

This is part of the curvature calculus underlying the Bochner argument in
Gu–Yau, `critical-points.pdf`, §2. The proof uses Mathlib's actual Levi-Civita
metric-compatibility theorem, not an assumed curvature symmetry or Bochner
formula. It does not require first-slot tensoriality or a bundled pointwise
curvature tensor, and does not replace the pointwise C∞ hypotheses by a C¹
tensoriality interface.
-/

@[expose] public section

open Bundle Filter Set VectorField
open scoped Manifold ContDiff Topology

noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]

private lemma scalar_mvfderiv_congr {f g : M → ℝ} {x : M} (h : f =ᶠ[𝓝 x] g) :
    mvfderiv model f x = mvfderiv model g x := by
  unfold mvfderiv
  rw [h.mfderiv_eq (I := model) (I' := 𝓘(ℝ, ℝ))]
  rfl

variable [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

local instance curvatureMetricSkewC1 : IsContMDiffRiemannianBundle model 1 Plane
    (fun x : M ↦ TangentSpace model x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

local notation "∇" => CovariantDerivative.leviCivitaConnection model M

private lemma mvfderiv_inner_twice
    (X Y Z W : ∀ y : M, TangentSpace model y) {x : M}
    (hY : ContMDiffAt model model.tangent ∞ (fun y ↦ (Y y : TangentBundle model M)) x)
    (hZ : ContMDiffAt model model.tangent ∞ (fun y ↦ (Z y : TangentBundle model M)) x)
    (hW : ContMDiffAt model model.tangent ∞ (fun y ↦ (W y : TangentBundle model M)) x) :
    mvfderiv model (fun y ↦ mvfderiv model (fun z ↦ inner ℝ (Z z) (W z)) y (Y y)) x (X x) =
      inner ℝ (∇ (fun y ↦ ∇ Z y (Y y)) x (X x)) (W x) +
        inner ℝ (∇ Z x (Y x)) (∇ W x (X x)) +
        inner ℝ (∇ Z x (X x)) (∇ W x (Y x)) +
        inner ℝ (Z x) (∇ (fun y ↦ ∇ W y (Y y)) x (X x)) := by
  have hm := CovariantDerivative.isMetricCompatible_leviCivitaConnection model (M := M)
  have hYZ := leviCivita_contMDiffAt Y Z hY hZ
  have hYW := leviCivita_contMDiffAt Y W hY hW
  have hZ₁ : ∀ᶠ y in 𝓝 x, ContMDiffAt model model.tangent 1
      (fun z ↦ (Z z : TangentBundle model M)) y :=
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp (hZ.of_le (by simp))
  have hW₁ : ∀ᶠ y in 𝓝 x, ContMDiffAt model model.tangent 1
      (fun z ↦ (W z : TangentBundle model M)) y :=
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp (hW.of_le (by simp))
  have he : (fun y ↦ mvfderiv model (fun z ↦ inner ℝ (Z z) (W z)) y (Y y)) =ᶠ[𝓝 x]
      (fun y ↦ inner ℝ (∇ Z y (Y y)) (W y) + inner ℝ (Z y) (∇ W y (Y y))) := by
    filter_upwards [hZ₁, hW₁] with y hZy hWy
    exact hm.mvfderiv_inner_eq Y (hZy.mdifferentiableAt one_ne_zero)
      (hWy.mdifferentiableAt one_ne_zero)
  have hd : mvfderiv model
      (fun y ↦ mvfderiv model (fun z ↦ inner ℝ (Z z) (W z)) y (Y y)) x =
      mvfderiv model
        (fun y ↦ inner ℝ (∇ Z y (Y y)) (W y) + inner ℝ (Z y) (∇ W y (Y y))) x := by
    exact scalar_mvfderiv_congr he
  rw [hd, mvfderiv_fun_add ((hYZ.inner_bundle hW).mdifferentiableAt (by simp))
    ((hZ.inner_bundle hYW).mdifferentiableAt (by simp))]
  simp only [add_apply]
  rw [hm.mvfderiv_inner_eq X (hYZ.mdifferentiableAt (by simp)) (hW.mdifferentiableAt (by simp)),
    hm.mvfderiv_inner_eq X (hZ.mdifferentiableAt (by simp)) (hYW.mdifferentiableAt (by simp))]
  ring

/-- The actual curvature is skew with respect to the metric in its last two slots. -/
theorem curvature_inner_skew
    (X Y Z W : ∀ y : M, TangentSpace model y) {x : M}
    (hX : ContMDiffAt model model.tangent ∞ (fun y ↦ (X y : TangentBundle model M)) x)
    (hY : ContMDiffAt model model.tangent ∞ (fun y ↦ (Y y : TangentBundle model M)) x)
    (hZ : ContMDiffAt model model.tangent ∞ (fun y ↦ (Z y : TangentBundle model M)) x)
    (hW : ContMDiffAt model model.tangent ∞ (fun y ↦ (W y : TangentBundle model M)) x) :
    inner ℝ (curvature X Y Z x) (W x) = -inner ℝ (Z x) (curvature X Y W x) := by
  have hcomm := mvfderiv_mlieBracketAt (hZ.inner_bundle hW) hX hY
  rw [mvfderiv_inner_twice X Y Z W hY hZ hW,
    mvfderiv_inner_twice Y X Z W hX hZ hW] at hcomm
  have hm := (CovariantDerivative.isMetricCompatible_leviCivitaConnection model (M := M)).mvfderiv_inner_eq
    (mlieBracket model X Y) (hZ.mdifferentiableAt (by simp)) (hW.mdifferentiableAt (by simp))
  simp only [curvature, inner_sub_left, inner_sub_right]
  linarith

end CriticalPoint
