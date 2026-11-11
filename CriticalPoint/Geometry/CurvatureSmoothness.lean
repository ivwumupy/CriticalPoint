module

public import CriticalPoint.Geometry.Curvature
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Local smoothness of curvature evaluations

`curvature_contMDiffAt` proves that `curvature X Y Z` is a smooth tangent
section at `x` when each of `X,Y,Z` is smooth at `x`. The statement retains
the original smooth surface, metric, and actual Levi-Civita curvature. No
global field regularity or pointwise curvature-tensor representation is used.

Mathlib's `ContMDiffAt.mlieBracket_vectorField` gives genuine local C∞
regularity of the actual Lie bracket. Its two finite-or-infinite order
parameters are specialized to the top of `ℕ∞`, and its manifold regularity
certificates follow from the given C∞ manifold. In particular, no pointwise
torsion equality is substituted as a neighborhood identity, and no eventual
C∞ regularity is inferred. Applying proved LC smoothness twice makes the two
iterated derivatives smooth; applying it to the smooth bracket and `Z`
handles the third term. Two smooth section subtractions give the definition.

This is a curvature-calculus prerequisite for the Gu–Yau,
`critical-points.pdf`, §2 development. It supplies the local-frame evaluation
regularity needed for smoothness of actual Gaussian curvature and its scalar
invariants, independently of the pointwise tensor constructor.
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

local instance curvatureSmoothnessMetricC1 : IsContMDiffRiemannianBundle model 1 Plane
    (fun x : M ↦ TangentSpace model x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

local instance curvatureSmoothnessManifoldC2 : IsManifold model (minSmoothness ℝ 2) M :=
  IsManifold.of_le (n := ∞) (by simp)

local instance curvatureSmoothnessManifoldSucc : IsManifold model (∞ + 1) M := by
  simpa using (inferInstance : IsManifold model ∞ M)

local notation "∇" => CovariantDerivative.leviCivitaConnection model M

/-- The actual curvature section is smooth wherever its three input fields are smooth. -/
theorem curvature_contMDiffAt
    (X Y Z : ∀ y : M, TangentSpace model y) {x : M}
    (hX : ContMDiffAt model model.tangent ∞ (fun y ↦ (X y : TangentBundle model M)) x)
    (hY : ContMDiffAt model model.tangent ∞ (fun y ↦ (Y y : TangentBundle model M)) x)
    (hZ : ContMDiffAt model model.tangent ∞ (fun y ↦ (Z y : TangentBundle model M)) x) :
    ContMDiffAt model model.tangent ∞
      (fun y ↦ (curvature X Y Z y : TangentBundle model M)) x := by
  have hbracket : ContMDiffAt model model.tangent ∞
      (fun y ↦ (mlieBracket model X Y y : TangentBundle model M)) x :=
    hX.mlieBracket_vectorField (m := (⊤ : ℕ∞)) (n := (⊤ : ℕ∞)) hY (by simp)
  have hA := leviCivita_contMDiffAt X (fun y ↦ ∇ Z y (Y y)) hX
    (leviCivita_contMDiffAt Y Z hY hZ)
  have hB := leviCivita_contMDiffAt Y (fun y ↦ ∇ Z y (X y)) hY
    (leviCivita_contMDiffAt X Z hX hZ)
  have hC := leviCivita_contMDiffAt (mlieBracket model X Y) Z hbracket hZ
  simpa only [curvature, Pi.sub_apply] using (hA.sub_section hB).sub_section hC

end CriticalPoint
