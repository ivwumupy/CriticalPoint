module

public import CriticalPoint.Geometry.Surface

/-!
# Smoothness of metric duality and its inverse

The musical inverse associated with the exact ambient Riemannian bundle is a
smooth section of the Hom bundle. This shared result is used by gradient and
Levi-Civita differentiation: applying it to a smooth covector field recovers a
smooth vector field, without assuming that conclusion as extra geometry data.

The smooth-metric witness gives smoothness of `innerSL`. In local Hom-bundle
coordinates it is invertible by Riesz representation, and inverse-map calculus
makes its inverse smooth. Inversion commutes with the bundle coordinate changes,
so these local inverses describe the actual fiberwise musical inverse.

Source: standard Riemannian calculus used throughout Gu–Yau,
`critical-points.pdf`, §2. The coordinate argument follows Mathlib's smoothness
proof for vector-field pullbacks. Extracted from the checked gradient proof.
-/

@[expose] public section

open Bundle ContinuousLinearMap
open scoped Manifold ContDiff Topology

noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

private lemma innerSL_contMDiff :
    ContMDiff model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane →L[ℝ] ℝ)) ∞
      (fun x : M ↦ TotalSpace.mk' (Plane →L[ℝ] Plane →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace model y →L[ℝ] TangentSpace model y →L[ℝ] ℝ) x
        (innerSL ℝ : TangentSpace model x →L[ℝ] TangentSpace model x →L[ℝ] ℝ)) := by
  rcases IsContMDiffRiemannianBundle.exists_contMDiff
      (IB := model) (n := ∞) (F := Plane) (E := TangentSpace model (M := M)) with
    ⟨g, hg, he⟩
  have heq : g = fun x : M ↦
      (innerSL ℝ : TangentSpace model x →L[ℝ] TangentSpace model x →L[ℝ] ℝ) := by
    funext x
    ext v w
    exact (he x v w).symm
  rwa [heq] at hg

/-- The inverse musical map of a smooth metric is a smooth bundle morphism. -/
theorem innerSL_inverse_contMDiff :
    ContMDiff model (model.prod 𝓘(ℝ, (Plane →L[ℝ] ℝ) →L[ℝ] Plane)) ∞
      (fun x : M ↦ TotalSpace.mk' ((Plane →L[ℝ] ℝ) →L[ℝ] Plane)
        (E := fun y : M ↦ (TangentSpace model y →L[ℝ] ℝ) →L[ℝ] TangentSpace model y) x
        (innerSL ℝ : TangentSpace model x →L[ℝ]
          (TangentSpace model x →L[ℝ] ℝ)).inverse) := by
  intro x₀
  let E := TangentSpace model (M := M)
  let D := fun x : M ↦ TangentSpace model x →L[ℝ] ℝ
  let g : ∀ x : M, E x →L[ℝ] D x := fun x ↦ innerSL ℝ
  have hg : ContMDiffAt model 𝓘(ℝ, Plane →L[ℝ] (Plane →L[ℝ] ℝ)) ∞
      (fun x ↦ inCoordinates Plane E (Plane →L[ℝ] ℝ) D x₀ x x₀ x (g x)) x₀ :=
    ((contMDiffAt_hom_bundle _).mp (innerSL_contMDiff (M := M) x₀)).2
  have hginv : (inCoordinates Plane E (Plane →L[ℝ] ℝ) D x₀ x₀ x₀ x₀ (g x₀)).IsInvertible := by
    rw [inCoordinates_eq (FiberBundle.mem_baseSet_trivializationAt' x₀)
      (FiberBundle.mem_baseSet_trivializationAt' x₀)]
    apply isInvertible_equiv.comp
    apply ContinuousLinearMap.IsInvertible.comp _ isInvertible_equiv
    exact ⟨(InnerProductSpace.toDual ℝ (E x₀)).toContinuousLinearEquiv, rfl⟩
  have hi : ContMDiffAt model 𝓘(ℝ, (Plane →L[ℝ] ℝ) →L[ℝ] Plane) ∞
      (fun x ↦ (inCoordinates Plane E (Plane →L[ℝ] ℝ) D x₀ x x₀ x (g x)).inverse) x₀ :=
    hginv.contDiffAt_map_inverse.contMDiffAt.comp x₀ hg
  refine (contMDiffAt_hom_bundle _).mpr ⟨contMDiffAt_id, ?_⟩
  apply hi.congr_of_eventuallyEq
  have hE : (trivializationAt Plane E x₀).baseSet ∈ 𝓝 x₀ :=
    (trivializationAt Plane E x₀).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' x₀)
  have hD : (trivializationAt (Plane →L[ℝ] ℝ) D x₀).baseSet ∈ 𝓝 x₀ :=
    (trivializationAt (Plane →L[ℝ] ℝ) D x₀).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' x₀)
  filter_upwards [hE, hD] with x hx hx'
  rw [inCoordinates_eq hx hx', inCoordinates_eq hx' (by exact hx)]
  simp only [inverse_equiv_comp, inverse_comp_equiv, ContinuousLinearEquiv.symm_symm]
  rfl

end CriticalPoint
