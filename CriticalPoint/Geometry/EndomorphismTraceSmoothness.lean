module

public import CriticalPoint.Geometry.EndomorphismTrace
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Trace

/-!
# Smoothness of the actual endomorphism trace

The fiberwise linear trace of a tangent endomorphism field is C-infinity at a
point whenever the actual Hom-bundle section is C-infinity there. The existing
smooth Riemannian surface and all its tangent structures remain unchanged. No
global regularity of the field, supplied frame, trace law, or germ is assumed.

The native Hom-bundle interface makes the operator's actual bundle coordinates
smooth at the point. Trace on the fixed model endomorphism space is a continuous
linear functional: algebraic trace is linear, and that model space is finite
dimensional. Composition therefore gives a smooth scalar coordinate trace.

On the open baseSet of the actual trivialization, the coordinate operator is
conjugate to the actual fiber operator by its genuine continuous linear
equivalence. Trace invariance proves a neighborhood equality of the two scalar
functions. Transfer along that germ finishes the proof. Conjugacy holds there
for arbitrary fields; no eventual C-infinity regularity is inferred from center
regularity, and no first-derivative identity is promoted to C-infinity.

Source: smoothness of trace on finite-rank vector bundles. This is the regularity
prerequisite for actual Hessian/Laplacian and Delta-K invariants in Gu–Yau, §2;
Laplacian wrappers and the final paper theorems remain separate.
-/

@[expose] public section

open Bundle FiberBundle Filter
open scoped Manifold ContDiff Topology

noncomputable section
namespace CriticalPoint

private def modelEndomorphismTrace : (Plane →L[ℝ] Plane) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ LinearMap.trace ℝ Plane A.toLinearMap
      map_add' := fun A B ↦ (LinearMap.trace ℝ Plane).map_add A.toLinearMap B.toLinearMap
      map_smul' := fun a A ↦ (LinearMap.trace ℝ Plane).map_smul a A.toLinearMap }

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]

/-- Taking the actual fiberwise trace preserves point-local C-infinity regularity of a Hom section. -/
theorem contMDiffAt_trace_endomorphism
    [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]
    (Q : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y) {x : M}
    (hQ : ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y (Q y)) x) :
    ContMDiffAt model 𝓘(ℝ, ℝ) ∞
      (fun y ↦ LinearMap.trace ℝ (TangentSpace model y) (Q y).toLinearMap) x := by
  let t := trivializationAt Plane (TangentSpace model : M → Type _) x
  have hx : x ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ x
  let C : M → Plane →L[ℝ] Plane := fun y ↦ ContinuousLinearMap.inCoordinates
    Plane (TangentSpace model : M → Type _) Plane (TangentSpace model : M → Type _)
    x y x y (Q y)
  have hC : ContMDiffAt model 𝓘(ℝ, Plane →L[ℝ] Plane) ∞ C x :=
    ((contMDiffAt_hom_bundle (IB := model) (IM := model) (n := ∞)
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y (Q y))).mp hQ).2
  have htrace : (fun y ↦ LinearMap.trace ℝ (TangentSpace model y) (Q y).toLinearMap)
      =ᶠ[𝓝 x] (fun y ↦ modelEndomorphismTrace (C y)) := by
    filter_upwards [t.open_baseSet.mem_nhds hx] with y hy
    change LinearMap.trace ℝ (TangentSpace model y) (Q y).toLinearMap =
      LinearMap.trace ℝ Plane (ContinuousLinearMap.inCoordinates
        Plane (TangentSpace model : M → Type _) Plane (TangentSpace model : M → Type _)
        x y x y (Q y)).toLinearMap
    rw [ContinuousLinearMap.inCoordinates_eq hy hy]
    simpa only [LinearEquiv.conj_apply, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.comp_assoc, ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap,
      ContinuousLinearEquiv.toLinearEquiv_symm] using
      (LinearMap.trace_conj' (Q y).toLinearMap
        (t.continuousLinearEquivAt ℝ y hy).toLinearEquiv).symm
  have hT : ContMDiffAt model 𝓘(ℝ, ℝ) ∞ (fun y ↦ modelEndomorphismTrace (C y)) x :=
    modelEndomorphismTrace.contMDiffAt.comp x hC
  exact hT.congr_of_eventuallyEq htrace

end CriticalPoint
