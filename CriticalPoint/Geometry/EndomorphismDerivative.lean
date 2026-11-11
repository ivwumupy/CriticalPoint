module

public import CriticalPoint.Geometry.Surface
import Mathlib.Geometry.Manifold.VectorBundle.Tensoriality
import Mathlib.Tactic.Abel

/-!
# The Levi-Civita derivative of a tangent endomorphism

For an endomorphism field `Q` differentiable in the actual tangent Hom bundle,
`endomorphismDerivative Q x X₀ Y₀` is its covariant derivative in direction
`X₀`, applied to `Y₀`. It is continuous-linear in both tangent arguments and
uses the unchanged ambient Levi-Civita connection and Riemannian metric.

The defining operation on differentiable test fields is
`Y ↦ ∇(QY) x - Q x ∘ ∇Y x`. The connection Leibniz rule cancels the derivatives
of scalar coefficients, so this operation is tensorial in `Y`; additivity
follows from the connection and the fiberwise linearity of `Q`.
`TensorialAt.mkHom` descends it to the tangent fiber, and flipping its two
arguments puts the differentiation direction first. At points where `Q` is
not differentiable, the definition is zero, with no evaluation claim there.

This provides the induced derivative needed for differentiating the smooth
rank-one projection and forming its divergence in Gu–Yau §5.3, Proposition
5.5. Mathlib's `CovariantDerivative/Metric.lean` TODO records the absence of
an induced Hom-bundle connection. No such connection or projection
differential equation is assumed here; smoothness and the projection-divergence
identities are separate subsequent results.
-/

@[expose] public section

open Bundle
open scoped Manifold ContDiff

noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

local instance endomorphismDerivativeMetricC1 : IsContMDiffRiemannianBundle model 1 Plane
    (fun x : M ↦ TangentSpace model x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

private def endomorphismDerivativeAux
    (Q : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y)
    (Y : ∀ y : M, TangentSpace model y) (x : M) :
    TangentSpace model x →L[ℝ] TangentSpace model x :=
  CovariantDerivative.leviCivitaConnection model M (fun y ↦ Q y (Y y)) x -
    (Q x).comp (CovariantDerivative.leviCivitaConnection model M Y x)

private lemma endomorphismDerivativeAux_tensorial
    (Q : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y) {x : M}
    (hQ : MDifferentiableAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane))
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y (Q y)) x) :
    TensorialAt model Plane (fun Y ↦ endomorphismDerivativeAux Q Y x) x where
  smul {f} {Y} hf hY := by
    have hQY := hQ.clm_bundle_apply hY
    have hsmul : (fun y ↦ Q y ((f • Y) y)) = f • (fun y ↦ Q y (Y y)) := by
      funext y
      simp only [Pi.smul_apply', map_smul]
    ext X₀
    simp only [endomorphismDerivativeAux, hsmul,
      (CovariantDerivative.leviCivitaConnection model M).isCovariantDerivativeOn.leibniz hQY hf,
      (CovariantDerivative.leviCivitaConnection model M).isCovariantDerivativeOn.leibniz hY hf,
      sub_apply, smul_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, map_add, map_smul, smul_sub]
    abel
  add {Y} {Z} hY hZ := by
    have hQY := hQ.clm_bundle_apply hY
    have hQZ := hQ.clm_bundle_apply hZ
    have hadd : (fun y ↦ Q y ((Y + Z) y)) =
        (fun y ↦ Q y (Y y)) + (fun y ↦ Q y (Z y)) := by
      funext y
      simp only [Pi.add_apply, map_add]
    ext X₀
    simp only [endomorphismDerivativeAux, hadd,
      (CovariantDerivative.leviCivitaConnection model M).isCovariantDerivativeOn.add hQY hQZ,
      (CovariantDerivative.leviCivitaConnection model M).isCovariantDerivativeOn.add hY hZ,
      sub_apply, add_apply, ContinuousLinearMap.comp_apply, map_add]
    abel

/-- The covariant derivative of a tangent endomorphism field, with direction first.
It is zero at points where the actual Hom-bundle section is not differentiable. -/
@[no_expose] def endomorphismDerivative
    (Q : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y) (x : M) :
    TangentSpace model x →L[ℝ] TangentSpace model x →L[ℝ] TangentSpace model x := by
  classical
  exact if hQ : MDifferentiableAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane))
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y (Q y)) x then
    (TensorialAt.mkHom (fun Y ↦ endomorphismDerivativeAux Q Y x) x
      (endomorphismDerivativeAux_tensorial Q hQ)).flip
  else 0

/-- Evaluation of the actual endomorphism derivative on a differentiable test field.
No regularity of a field supplying the direction is needed. -/
theorem endomorphismDerivative_apply
    (Q : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y) {x : M}
    (hQ : MDifferentiableAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane))
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y (Q y)) x)
    (Y : ∀ y : M, TangentSpace model y)
    (hY : MDifferentiableAt model model.tangent (fun y ↦ (Y y : TangentBundle model M)) x)
    (X₀ : TangentSpace model x) :
    endomorphismDerivative Q x X₀ (Y x) =
      CovariantDerivative.leviCivitaConnection model M (fun y ↦ Q y (Y y)) x X₀ -
        Q x (CovariantDerivative.leviCivitaConnection model M Y x X₀) := by
  simp only [endomorphismDerivative, hQ, reduceDIte, ContinuousLinearMap.flip_apply,
    TensorialAt.mkHom_apply _ hY, endomorphismDerivativeAux, sub_apply,
    ContinuousLinearMap.comp_apply]

end CriticalPoint
