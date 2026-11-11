module

public import CriticalPoint.Geometry.Gradient

/-!
# Local smoothness of the Riemannian gradient

The gradient section is smooth at a point whenever its scalar function is smooth
there. Apply the local manifold-derivative theorem and the smooth inverse metric
duality map, keeping the existing Riemannian bundle instance. This local form of
`gradient_contMDiff` applies to logarithmic energy away from its zero set.
Source: the musical-duality construction in `Geometry.Gradient` and Gu–Yau §2.
-/

public section
open Bundle ContinuousLinearMap
open scoped Manifold ContDiff Topology
noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

/-- Local scalar smoothness gives local smoothness of the actual gradient. -/
theorem gradient_contMDiffAt (u : M → ℝ) {x : M}
    (hu : ContMDiffAt model 𝓘(ℝ, ℝ) ∞ u x) :
    ContMDiffAt model model.tangent ∞
      (fun y ↦ (gradient u y : TangentBundle model M)) x := by
  have hd : ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] ℝ)) ∞
      (fun y : M ↦ TotalSpace.mk' (Plane →L[ℝ] ℝ)
        (E := fun z : M ↦ TangentSpace model z →L[ℝ] ℝ) y
        (mfderiv model 𝓘(ℝ, ℝ) u y)) x := by
    refine (contMDiffAt_hom_bundle _).mpr ⟨contMDiffAt_id, ?_⟩
    have h := hu.mfderiv_const (m := ∞) (by simp)
    convert h using 1
    funext y
    ext v
    simp [inTangentCoordinates, inCoordinates, ContinuousLinearMap.one_def]
    rfl
  have h := (innerSL_inverse_contMDiff (M := M) x).clm_bundle_apply hd
  convert h using 1
  funext y
  apply TotalSpace.ext
  · rfl
  · apply heq_of_eq
    change (InnerProductSpace.toDual ℝ (TangentSpace model y)).symm _ =
      (innerSL ℝ : TangentSpace model y →L[ℝ]
        (TangentSpace model y →L[ℝ] ℝ)).inverse _
    let e : TangentSpace model y ≃L[ℝ] (TangentSpace model y →L[ℝ] ℝ) :=
      (InnerProductSpace.toDual ℝ (TangentSpace model y)).toContinuousLinearEquiv
    change e.symm _ = (e : TangentSpace model y →L[ℝ] (TangentSpace model y →L[ℝ] ℝ)).inverse _
    rw [inverse_equiv]
    rfl

end CriticalPoint
