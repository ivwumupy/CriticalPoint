module

public import CriticalPoint.Geometry.CurvatureLinearity
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Tactic.Abel

/-!
# Additivity in the three curvature slots

`curvature_add_right` proves additivity in the field being differentiated.
`curvature_add_left` and `curvature_add_middle` give the two direction-slot
laws. Each statement uses direct pointwise addition of sections and separate
C∞-at-the-point hypotheses for all four fields. The actual standard-sign
curvature, Riemannian metric, and Levi-Civita connection are unchanged.

For the third slot, pointwise C∞ gives eventual C¹ of the two summand fields,
so connection additivity holds near the point. Actual connection locality
allows that identity to be differentiated once more. Both outer sections
are differentiable at the point by the proved LC smoothness; expanding them
and the bracket term gives the required sum. No eventual C∞ assertion is
used. In the first direction, direction linearity is a global field identity,
and the remaining section-addition and Lie-bracket-addition steps require
only the stated pointwise regularity. Unconditional curvature swap then gives
the middle-slot law.

These are curvature-calculus prerequisites for Gu–Yau, `critical-points.pdf`,
§2. Together with the scalar laws they support smooth-only pointwise descent;
this module neither packages the curvature tensor nor applies the merely
differentiable-input `TensorialAt` interface to a second-order expression.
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

local instance curvatureAdditivityMetricC1 : IsContMDiffRiemannianBundle model 1 Plane
    (fun x : M ↦ TangentSpace model x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

local notation "∇" => CovariantDerivative.leviCivitaConnection model M

private lemma leviCivita_add_twice
    (Y Z W : ∀ y : M, TangentSpace model y) {x : M}
    (hY : ContMDiffAt model model.tangent ∞ (fun y ↦ (Y y : TangentBundle model M)) x)
    (hZ : ContMDiffAt model model.tangent ∞ (fun y ↦ (Z y : TangentBundle model M)) x)
    (hW : ContMDiffAt model model.tangent ∞ (fun y ↦ (W y : TangentBundle model M)) x)
    (v : TangentSpace model x) :
    ∇ (fun y ↦ ∇ (Z + W) y (Y y)) x v =
      ∇ (fun y ↦ ∇ Z y (Y y)) x v + ∇ (fun y ↦ ∇ W y (Y y)) x v := by
  have hA := leviCivita_contMDiffAt Y Z hY hZ
  have hB := leviCivita_contMDiffAt Y W hY hW
  have hsum := hA.add_section hB
  have hleft := leviCivita_contMDiffAt Y (Z + W) hY (hZ.add_section hW)
  have hZ₁ : ∀ᶠ y in 𝓝 x, ContMDiffAt model model.tangent 1
      (fun z ↦ (Z z : TangentBundle model M)) y :=
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp (hZ.of_le (by simp))
  have hW₁ : ∀ᶠ y in 𝓝 x, ContMDiffAt model model.tangent 1
      (fun z ↦ (W z : TangentBundle model M)) y :=
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp (hW.of_le (by simp))
  have he : ∀ᶠ y in 𝓝 x,
      ∇ (Z + W) y (Y y) = ∇ Z y (Y y) + ∇ W y (Y y) := by
    filter_upwards [hZ₁, hW₁] with y hZy hWy
    simp only [(∇).isCovariantDerivativeOnUniv.add (hZy.mdifferentiableAt one_ne_zero)
      (hWy.mdifferentiableAt one_ne_zero), add_apply]
  have heq := (∇).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (hleft.mdifferentiableAt (by simp)) (hsum.mdifferentiableAt (by simp)) (by simp) he
  simpa only [add_apply] using
    congrArg (fun A : TangentSpace model x →L[ℝ] TangentSpace model x ↦ A v)
      (heq.trans ((∇).isCovariantDerivativeOnUniv.add
        (hA.mdifferentiableAt (by simp)) (hB.mdifferentiableAt (by simp))))

/-- Additivity in the third curvature field, with all regularity local at the point. -/
theorem curvature_add_right
    (X Y Z W : ∀ y : M, TangentSpace model y) {x : M}
    (hX : ContMDiffAt model model.tangent ∞ (fun y ↦ (X y : TangentBundle model M)) x)
    (hY : ContMDiffAt model model.tangent ∞ (fun y ↦ (Y y : TangentBundle model M)) x)
    (hZ : ContMDiffAt model model.tangent ∞ (fun y ↦ (Z y : TangentBundle model M)) x)
    (hW : ContMDiffAt model model.tangent ∞ (fun y ↦ (W y : TangentBundle model M)) x) :
    curvature X Y (Z + W) x = curvature X Y Z x + curvature X Y W x := by
  unfold curvature
  rw [leviCivita_add_twice Y Z W hY hZ hW (X x),
    leviCivita_add_twice X Z W hX hZ hW (Y x),
    (∇).isCovariantDerivativeOnUniv.add
      (hZ.mdifferentiableAt (by simp)) (hW.mdifferentiableAt (by simp))]
  simp only [add_apply]
  abel

/-- Additivity in the first direction, with the uniform local-smooth-field interface. -/
theorem curvature_add_left
    (X X' Y Z : ∀ y : M, TangentSpace model y) {x : M}
    (hX : ContMDiffAt model model.tangent ∞ (fun y ↦ (X y : TangentBundle model M)) x)
    (hX' : ContMDiffAt model model.tangent ∞ (fun y ↦ (X' y : TangentBundle model M)) x)
    (_hY : ContMDiffAt model model.tangent ∞ (fun y ↦ (Y y : TangentBundle model M)) x)
    (hZ : ContMDiffAt model model.tangent ∞ (fun y ↦ (Z y : TangentBundle model M)) x) :
    curvature (X + X') Y Z x = curvature X Y Z x + curvature X' Y Z x := by
  have hA := leviCivita_contMDiffAt X Z hX hZ
  have hB := leviCivita_contMDiffAt X' Z hX' hZ
  have he : (fun y ↦ ∇ Z y ((X + X') y)) =
      (fun y ↦ ∇ Z y (X y)) + (fun y ↦ ∇ Z y (X' y)) := by
    funext y
    simp only [Pi.add_apply, map_add]
  have hb := mlieBracket_add_left (I := model) (V := X) (V₁ := X') (W := Y)
    (hX.mdifferentiableAt (by simp)) (hX'.mdifferentiableAt (by simp))
  unfold curvature
  rw [he, (∇).isCovariantDerivativeOnUniv.add
    (hA.mdifferentiableAt (by simp)) (hB.mdifferentiableAt (by simp)), hb]
  simp only [Pi.add_apply, map_add, add_apply]
  abel

/-- Additivity in the second curvature direction, by antisymmetry and first-slot additivity. -/
theorem curvature_add_middle
    (X Y Y' Z : ∀ y : M, TangentSpace model y) {x : M}
    (hX : ContMDiffAt model model.tangent ∞ (fun y ↦ (X y : TangentBundle model M)) x)
    (hY : ContMDiffAt model model.tangent ∞ (fun y ↦ (Y y : TangentBundle model M)) x)
    (hY' : ContMDiffAt model model.tangent ∞ (fun y ↦ (Y' y : TangentBundle model M)) x)
    (hZ : ContMDiffAt model model.tangent ∞ (fun y ↦ (Z y : TangentBundle model M)) x) :
    curvature X (Y + Y') Z x = curvature X Y Z x + curvature X Y' Z x := by
  rw [curvature_swap X (Y + Y') Z x,
    curvature_add_left Y Y' X Z hY hY' hX hZ,
    curvature_swap Y X Z x, curvature_swap Y' X Z x]
  abel

end CriticalPoint
