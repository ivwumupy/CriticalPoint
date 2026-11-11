module

public import CriticalPoint.Geometry.GaussianCurvature
import CriticalPoint.Geometry.CurvatureSmoothness
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Smoothness of the actual Gaussian curvature

The Gaussian curvature of the caller's actual smooth Riemannian metric is
C-infinity. No compactness, orientation, extra tensor regularity, or globally
smooth orthonormal frame is assumed, and no metric or tangent norm is replaced.

At a point choose an orthonormal basis for its actual metric. The canonical
extensions of its two vectors are genuinely C-infinity on neighborhoods: the
native extension theorem proves this from constant coordinates in the smooth
bundle's actual trivialization. Restrict to a common open neighborhood. This
gives C-infinity at every point there; it is not an invalid inference of eventual
C-infinity from regularity only at the center.

The Gram determinant of these fields equals one at the center, and continuity
makes it nonzero nearby. The actual curvature evaluation and bundle inner product
make the numerator smooth. The proved actual Gauss form identifies Gaussian
curvature with this numerator divided by the Gram determinant as a germ. Smooth
division and germ congruence prove the result at every point. No regularity of
the pointwise orthonormal-basis choice is used.

Source: standard smoothness of Gaussian curvature for a smooth Riemannian metric,
supporting the actual scalar curvature invariants in Gu–Yau, §2. Laplacian
regularity and the final paper theorems are separate results, not asserted here.
-/

public section

open Bundle Set Filter
open scoped Manifold ContDiff Topology

noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

private lemma gaussianCurvature_gram_identity (x : M) (v w : TangentSpace model x) :
    gaussianCurvature x *
      (inner ℝ v v * inner ℝ w w - inner ℝ v w * inner ℝ w v) =
      inner ℝ (curvatureTensor x v w w) v := by
  rw [curvatureTensor_eq_gauss_form]
  simp only [real_inner_smul_left, inner_sub_left]
  ring

/-- The actual Gaussian curvature is globally C-infinity for the existing smooth metric. -/
theorem gaussianCurvature_contMDiff :
    ContMDiff model 𝓘(ℝ, ℝ) ∞ (gaussianCurvature (M := M)) := by
  intro x
  have hdim : Module.finrank ℝ (TangentSpace model x) = 2 := by
    change Module.finrank ℝ Plane = 2
    simp [Plane]
  let b : OrthonormalBasis (Fin 2) ℝ (TangentSpace model x) :=
    (stdOrthonormalBasis ℝ (TangentSpace model x)).reindex (finCongr hdim)
  let X : ∀ y : M, TangentSpace model y := FiberBundle.extend Plane (b 0)
  let Y : ∀ y : M, TangentSpace model y := FiberBundle.extend Plane (b 1)
  obtain ⟨s, hs, hX⟩ := FiberBundle.exists_contMDiffOn_extend (k := ∞) model Plane (b 0)
  obtain ⟨t, ht, hY⟩ := FiberBundle.exists_contMDiffOn_extend (k := ∞) model Plane (b 1)
  obtain ⟨U, hUst, hU, hxU⟩ := mem_nhds_iff.mp (inter_mem hs ht)
  have hXU : ContMDiffOn model model.tangent ∞
      (fun y ↦ (X y : TangentBundle model M)) U :=
    hX.mono (fun _ hy ↦ (hUst hy).1)
  have hYU : ContMDiffOn model model.tangent ∞
      (fun y ↦ (Y y : TangentBundle model M)) U :=
    hY.mono (fun _ hy ↦ (hUst hy).2)
  have hXA (y : M) (hy : y ∈ U) : ContMDiffAt model model.tangent ∞
      (fun z ↦ (X z : TangentBundle model M)) y :=
    (hXU y hy).contMDiffAt (hU.mem_nhds hy)
  have hYA (y : M) (hy : y ∈ U) : ContMDiffAt model model.tangent ∞
      (fun z ↦ (Y z : TangentBundle model M)) y :=
    (hYU y hy).contMDiffAt (hU.mem_nhds hy)
  let N : M → ℝ := fun y ↦ inner ℝ (curvature X Y Y y) (X y)
  let D : M → ℝ := fun y ↦ inner ℝ (X y) (X y) * inner ℝ (Y y) (Y y) -
    inner ℝ (X y) (Y y) * inner ℝ (Y y) (X y)
  have hN : ContMDiffAt model 𝓘(ℝ, ℝ) ∞ N x :=
    (curvature_contMDiffAt X Y Y (hXA x hxU) (hYA x hxU) (hYA x hxU)).inner_bundle
      (IB := model) (hXA x hxU)
  have hD : ContMDiffAt model 𝓘(ℝ, ℝ) ∞ D x :=
    (((hXA x hxU).inner_bundle (IB := model) (hXA x hxU)).mul
      ((hYA x hxU).inner_bundle (IB := model) (hYA x hxU))).sub
        (((hXA x hxU).inner_bundle (IB := model) (hYA x hxU)).mul
          ((hYA x hxU).inner_bundle (IB := model) (hXA x hxU)))
  have hDx : D x = 1 := by
    simp [D, X, Y, FiberBundle.extend_apply_self, b.inner_eq_ite]
  have hD0 : D x ≠ 0 := by simp [hDx]
  refine (hN.div₀ hD hD0).congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hxU, hD.continuousAt.eventually_ne hD0] with y hy hDy
  apply (eq_div_iff hDy).mpr
  change gaussianCurvature y *
    (inner ℝ (X y) (X y) * inner ℝ (Y y) (Y y) -
      inner ℝ (X y) (Y y) * inner ℝ (Y y) (X y)) =
    inner ℝ (curvature X Y Y y) (X y)
  rw [← curvatureTensor_apply X Y Y (hXA y hy) (hYA y hy) (hYA y hy)]
  exact gaussianCurvature_gram_identity y (X y) (Y y)

end CriticalPoint
