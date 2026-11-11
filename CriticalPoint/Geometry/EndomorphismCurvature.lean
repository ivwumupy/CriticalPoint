module

public import CriticalPoint.Geometry.EndomorphismDerivativeSmoothness
public import CriticalPoint.Geometry.CurvatureTensor
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Tactic.Abel

/-!
# Actual curvature of the induced endomorphism derivative

For a tangent Hom field `Q` and direction fields `X,Y` smooth only at `x`,
`endomorphismDerivative_commutator` identifies the antisymmetrized iterated
induced derivative, minus its actual Lie-bracket correction, with
`R(X,Y) ∘ Q - Q ∘ R(X,Y)`. The curvature tensor is the actual standard-sign
Levi-Civita tensor, and all metric, norm, action and bundle data are unchanged.

Take a genuine smooth center-extension `Z` of the tangent vector being tested.
The actual product rule expands `∇_Y(Q Z)` as `(D_Y Q) Z + Q(∇_Y Z)` on a
neighborhood. Only eventual C¹ regularity of `Q,Z` is used for this identity;
pointwise C∞ is never promoted to eventual C∞. The proved local Hom smoothness
of `D_Y Q` and actual Levi-Civita smoothness supply the regularity needed to
substitute that germ under the outer covariant derivative. Expanding once more
and antisymmetrizing cancels the cross terms. The remaining expression is
exactly curvature on `Q Z` minus `Q` applied to curvature on `Z`, and the real
center values identify it with the tensor formula. No normal frame is used.

Source role: the induced-connection curvature identity needed for the finite-
type Killing integrability and curvature-invariant preservation behind the
Beig–Chruściel–Schoen input to Gu–Yau, `critical-points.pdf`, Theorem 1.2. The
module proves neither Killing preservation of Gaussian curvature nor genericity.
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

local instance endomorphismCurvatureMetricC1 : IsContMDiffRiemannianBundle model 1 Plane
    (fun x : M ↦ TangentSpace model x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

local notation "∇" => CovariantDerivative.leviCivitaConnection model M

private lemma endomorphismCurvature_product
    (Q : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y)
    (Z : ∀ y : M, TangentSpace model y) {x : M}
    (hQ : MDifferentiableAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane))
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y (Q y)) x)
    (hZ : MDifferentiableAt model model.tangent (fun y ↦ (Z y : TangentBundle model M)) x)
    (v : TangentSpace model x) :
    ∇ (fun y ↦ Q y (Z y)) x v =
      endomorphismDerivative Q x v (Z x) + Q x (∇ Z x v) :=
  (eq_sub_iff_add_eq.mp (endomorphismDerivative_apply Q hQ Z hZ v)).symm

private lemma endomorphismCurvature_product_twice
    (Q : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y)
    (Y Z : ∀ y : M, TangentSpace model y) {x : M}
    (hQ : ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y (Q y)) x)
    (hY : ContMDiffAt model model.tangent ∞ (fun y ↦ (Y y : TangentBundle model M)) x)
    (hZ : ContMDiffAt model model.tangent ∞ (fun y ↦ (Z y : TangentBundle model M)) x)
    (v : TangentSpace model x) :
    ∇ (fun y ↦ ∇ (fun z ↦ Q z (Z z)) y (Y y)) x v =
      endomorphismDerivative (fun y ↦ endomorphismDerivative Q y (Y y)) x v (Z x) +
        endomorphismDerivative Q x (Y x) (∇ Z x v) +
        endomorphismDerivative Q x v (∇ Z x (Y x)) +
        Q x (∇ (fun y ↦ ∇ Z y (Y y)) x v) := by
  let A : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y :=
    fun y ↦ endomorphismDerivative Q y (Y y)
  let W : ∀ y : M, TangentSpace model y := fun y ↦ ∇ Z y (Y y)
  have hA := endomorphismDerivative_hom_contMDiffAt Q Y hQ hY
  have hW := leviCivita_contMDiffAt Y Z hY hZ
  have hAZ := hA.clm_bundle_apply hZ
  have hQW := hQ.clm_bundle_apply hW
  have hsum := hAZ.add_section hQW
  have hleft := leviCivita_contMDiffAt Y (fun y ↦ Q y (Z y)) hY (hQ.clm_bundle_apply hZ)
  have hQ₁ : ∀ᶠ y in 𝓝 x, ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) 1
      (fun z ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun w : M ↦ TangentSpace model w →L[ℝ] TangentSpace model w) z (Q z)) y :=
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp (hQ.of_le (by simp))
  have hZ₁ : ∀ᶠ y in 𝓝 x, ContMDiffAt model model.tangent 1
      (fun z ↦ (Z z : TangentBundle model M)) y :=
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp (hZ.of_le (by simp))
  have he : ∀ᶠ y in 𝓝 x,
      ∇ (fun z ↦ Q z (Z z)) y (Y y) = A y (Z y) + Q y (W y) := by
    filter_upwards [hQ₁, hZ₁] with y hQy hZy
    exact endomorphismCurvature_product Q Z (hQy.mdifferentiableAt one_ne_zero)
      (hZy.mdifferentiableAt one_ne_zero) (Y y)
  have heq := (∇).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (hleft.mdifferentiableAt (by simp)) (hsum.mdifferentiableAt (by simp)) (by simp) he
  rw [heq, (∇).isCovariantDerivativeOnUniv.add
    (hAZ.mdifferentiableAt (by simp)) (hQW.mdifferentiableAt (by simp))]
  simp only [add_apply]
  rw [endomorphismCurvature_product A Z (hA.mdifferentiableAt (by simp))
      (hZ.mdifferentiableAt (by simp)) v,
    endomorphismCurvature_product Q W (hQ.mdifferentiableAt (by simp))
      (hW.mdifferentiableAt (by simp)) v]
  dsimp only [A, W]
  abel

/-- Actual curvature of the induced endomorphism derivative acts by the
commutator with the actual tangent curvature tensor. All smoothness is at `x`. -/
theorem endomorphismDerivative_commutator
    (Q : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y)
    (X Y : ∀ y : M, TangentSpace model y) {x : M}
    (hQ : ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y (Q y)) x)
    (hX : ContMDiffAt model model.tangent ∞ (fun y ↦ (X y : TangentBundle model M)) x)
    (hY : ContMDiffAt model model.tangent ∞ (fun y ↦ (Y y : TangentBundle model M)) x)
    (v : TangentSpace model x) :
    endomorphismDerivative (fun y ↦ endomorphismDerivative Q y (Y y)) x (X x) v -
        endomorphismDerivative (fun y ↦ endomorphismDerivative Q y (X y)) x (Y x) v -
        endomorphismDerivative Q x (mlieBracket model X Y x) v =
      curvatureTensor x (X x) (Y x) (Q x v) - Q x (curvatureTensor x (X x) (Y x) v) := by
  let Z : ∀ y : M, TangentSpace model y := FiberBundle.extend Plane v
  have hZ : ContMDiffAt model model.tangent ∞
      (fun y ↦ (Z y : TangentBundle model M)) x :=
    FiberBundle.contMDiffAt_extend model Plane v
  have hZv : Z x = v := FiberBundle.extend_apply_self Plane v
  rw [← hZv,
    curvatureTensor_apply X Y (fun y ↦ Q y (Z y)) hX hY (hQ.clm_bundle_apply hZ),
    curvatureTensor_apply X Y Z hX hY hZ]
  simp only [curvature]
  rw [endomorphismCurvature_product_twice Q Y Z hQ hY hZ (X x),
    endomorphismCurvature_product_twice Q X Z hQ hX hZ (Y x),
    endomorphismCurvature_product Q Z (hQ.mdifferentiableAt (by simp))
      (hZ.mdifferentiableAt (by simp)) (mlieBracket model X Y x)]
  simp only [map_sub]
  abel

end CriticalPoint
