module

public import CriticalPoint.Geometry.Musical
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Smoothness of the Riemannian gradient

`gradient_contMDiff` proves that the gradient defined in `Geometry.Surface` is a
smooth tangent-bundle section whenever the real function is smooth. It uses the
existing Riemannian bundle instance and its smooth metric, with no additional
regularity hypothesis on the gradient or the Levi-Civita connection.

The imported `Geometry.Musical` theorem supplies the smooth inverse of the
metric-duality map `innerSL`, proved by Riesz representation and smooth
inversion in Hom-bundle coordinates. The manifold derivative is a smooth
covector section by `ContMDiffAt.mfderiv_const`; applying that inverse metric
recovers exactly the existing musical-duality definition of `gradient`.

This is the standard Riemannian-calculus prerequisite used in Gu–Yau,
`critical-points.pdf`, §2. The inverse-coordinate argument follows Mathlib's
regularity proof for pullbacks of vector fields.
-/

@[expose] public section

open Bundle ContinuousLinearMap
open scoped Manifold ContDiff Topology

noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

private lemma mfderiv_contMDiff (u : M → ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) :
    ContMDiff model (model.prod 𝓘(ℝ, Plane →L[ℝ] ℝ)) ∞
      (fun x : M ↦ TotalSpace.mk' (Plane →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace model y →L[ℝ] ℝ) x
        (mfderiv model 𝓘(ℝ, ℝ) u x)) := by
  intro x₀
  refine (contMDiffAt_hom_bundle _).mpr ⟨contMDiffAt_id, ?_⟩
  have h := (hu x₀).mfderiv_const (m := ∞) (by simp)
  convert h using 1
  funext x
  ext v
  simp [inTangentCoordinates, inCoordinates, ContinuousLinearMap.one_def]
  rfl

variable [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

/-- A smooth real function has a smooth Riemannian gradient section. -/
theorem gradient_contMDiff (u : M → ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) :
    ContMDiff model model.tangent ∞
      (fun x ↦ (gradient u x : TangentBundle model M)) := by
  have h := (innerSL_inverse_contMDiff (M := M)).clm_bundle_apply (mfderiv_contMDiff u hu)
  convert h using 1
  funext x
  apply TotalSpace.ext
  · rfl
  · apply heq_of_eq
    change (InnerProductSpace.toDual ℝ (TangentSpace model x)).symm _ =
      (innerSL ℝ : TangentSpace model x →L[ℝ]
        (TangentSpace model x →L[ℝ] ℝ)).inverse _
    let e : TangentSpace model x ≃L[ℝ] (TangentSpace model x →L[ℝ] ℝ) :=
      (InnerProductSpace.toDual ℝ (TangentSpace model x)).toContinuousLinearEquiv
    change e.symm _ = (e : TangentSpace model x →L[ℝ] (TangentSpace model x →L[ℝ] ℝ)).inverse _
    rw [inverse_equiv]
    rfl

end CriticalPoint
