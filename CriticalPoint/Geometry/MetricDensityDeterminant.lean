module

public import CriticalPoint.Geometry.MetricDensity
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Tactic.Linarith

/-!
# Actual chart density and the normalization determinant

For the given smooth metric, a real linear equivalence `T` representing the
quadratic metric norm in the canonical chart has absolute determinant equal to
the actual chart density. The comparison uses the inverse canonical tangent
trivialization at the true inverse-chart point; neither that trivialization nor
the coordinate frame is assumed isometric or orthonormal.

The native inverse-chart derivative formula identifies the literal metric
components with the actual canonical frame. Polarization uses the given metric's
own symmetry to recover the full Gram matrix from the quadratic comparison.
The native orthonormal-coordinate Gram formula then gives determinant `det(T)^2`,
so the exposed square-root density is `|det(T)|`, for either orientation.

Source: the standard coordinate Riemannian density identity used in Gu–Yau,
Proposition2.2. This pointwise normalization supplies the density cancellation
in a later critical-residue argument, not a residue or integration theorem.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

open Bundle Set
open scoped Manifold ContDiff

noncomputable section
namespace CriticalPoint

private lemma metricDensity_det_gram (T : Plane ≃L[ℝ] Plane) :
    Matrix.det (Matrix.gram ℝ (fun i : Fin 2 ↦
      T ((EuclideanSpace.basisFun (Fin 2) ℝ) i))) =
        (LinearMap.det T.toLinearMap) ^ 2 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hm : Matrix.of (fun i j : Fin 2 ↦ b.repr (T (b j)) i) =
      LinearMap.toMatrix b.toBasis b.toBasis T.toLinearMap := by
    ext i j
    simp only [Matrix.of_apply, LinearMap.toMatrix_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis]
    rfl
  change Matrix.det (Matrix.gram ℝ (fun i : Fin 2 ↦ T (b i))) = _
  rw [Matrix.gram_eq_conjTranspose_mul b, hm, Matrix.det_mul, Matrix.det_conjTranspose]
  simp only [LinearMap.det_toMatrix, star_trivial, pow_two]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

private lemma metricDensity_inner_of_quadratic (g : SmoothMetric M) (q : M)
    (L : Plane →L[ℝ] TangentSpace model q) (T : Plane ≃L[ℝ] Plane)
    (hT : ∀ v : Plane, g.inner q (L v) (L v) = ‖T v‖ ^ 2) (v w : Plane) :
    g.inner q (L v) (L w) = inner ℝ (T v) (T w) := by
  have hs := hT (v + w)
  simp only [map_add, add_apply, norm_add_sq_real] at hs
  rw [g.symm q (L w) (L v)] at hs
  linarith [hT v, hT w]

private lemma metricDensity_frame_eq_inverseChart (p : M) (v : Plane) {z : Plane}
    (hz : z ∈ (extChartAt model p).target) :
    (trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ
        ((extChartAt model p).symm z) v =
      mfderiv model model (extChartAt model p).symm z
        ((NormedSpace.fromTangentSpace z).symm v) := by
  have hx : (extChartAt model p).symm z ∈ (chartAt Plane p).source := by
    simpa only [extChartAt_source] using (extChartAt model p).map_target hz
  have h := congrArg
    (fun L : Plane →L[ℝ] TangentSpace model ((extChartAt model p).symm z) ↦ L v)
    (TangentBundle.symmL_trivializationAt (I := model) hx)
  change (trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ
      ((extChartAt model p).symm z) v =
    mfderivWithin model model (extChartAt model p).symm (Set.range model)
      (extChartAt model p ((extChartAt model p).symm z))
      ((NormedSpace.fromTangentSpace (extChartAt model p ((extChartAt model p).symm z))).symm v)
    at h
  rw [(extChartAt model p).right_inv hz] at h
  simpa [model] using h

private lemma metricDensity_component_eq_frame (g : SmoothMetric M) (p : M) (i j : Fin 2)
    {z : Plane} (hz : z ∈ (extChartAt model p).target) :
    metricComponent g p i j z = g.inner ((extChartAt model p).symm z)
      ((trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ
        ((extChartAt model p).symm z) (EuclideanSpace.single i 1))
      ((trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ
        ((extChartAt model p).symm z) (EuclideanSpace.single j 1)) := by
  change g.inner ((extChartAt model p).symm z)
    (mfderiv model model (extChartAt model p).symm z
      ((NormedSpace.fromTangentSpace z).symm (EuclideanSpace.single i 1)))
    (mfderiv model model (extChartAt model p).symm z
      ((NormedSpace.fromTangentSpace z).symm (EuclideanSpace.single j 1))) = _
  rw [← metricDensity_frame_eq_inverseChart p (EuclideanSpace.single i 1) hz,
    ← metricDensity_frame_eq_inverseChart p (EuclideanSpace.single j 1) hz]

/-- A true quadratic normalization of the given metric has the actual chart
volume density as its absolute real determinant, without an orientation restriction. -/
theorem metricDensity_eq_abs_det (g : SmoothMetric M) (p : M) {z : Plane}
    (hz : z ∈ (extChartAt model p).target) (T : Plane ≃L[ℝ] Plane)
    (hT : ∀ v : Plane, g.inner ((extChartAt model p).symm z)
      ((trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ
        ((extChartAt model p).symm z) v)
      ((trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ
        ((extChartAt model p).symm z) v) = ‖T v‖ ^ 2) :
    metricDensity g p z = |LinearMap.det T.toLinearMap| := by
  have hgram : Matrix.of (fun i j : Fin 2 ↦ metricComponent g p i j z) =
      Matrix.gram ℝ (fun i : Fin 2 ↦ T ((EuclideanSpace.basisFun (Fin 2) ℝ) i)) := by
    ext i j
    change metricComponent g p i j z = inner ℝ
      (T ((EuclideanSpace.basisFun (Fin 2) ℝ) i)) (T ((EuclideanSpace.basisFun (Fin 2) ℝ) j))
    rw [metricDensity_component_eq_frame g p i j hz]
    simpa only [EuclideanSpace.basisFun_apply] using
      metricDensity_inner_of_quadratic g ((extChartAt model p).symm z)
        ((trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ
          ((extChartAt model p).symm z)) T hT
        ((EuclideanSpace.basisFun (Fin 2) ℝ) i) ((EuclideanSpace.basisFun (Fin 2) ℝ) j)
  rw [metricDensity, hgram, metricDensity_det_gram, Real.sqrt_sq_eq_abs]

end CriticalPoint
