module

public import CriticalPoint.Geometry.LaplacianCoordinates
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Actual coordinate contraction of bilinear derivative pairings

At a true chart point of the original smooth surface metric, a contraction over
an actual metric orthonormal tangent basis equals the double contraction by the
literal inverse coordinate metric in the genuine coordinate frame. The paired
maps take values in an arbitrary real normed space and the pairing is a continuous
bilinear form; no Hilbert structure on that value space is required.

The proof represents the scalar bilinear form on the tangent space by its native
Riesz endomorphism. Its trace is both the orthonormal-basis contraction and, by the
proved actual coordinate trace identity, the inverse-metric contraction. This
avoids assuming that coordinate trivializations are isometric or that the
operator-norm endomorphism fiber carries a Hilbert norm.

Source role: the local component variational equation for the actual tracefree
mass dual in Gu–Yau, `critical-points.pdf`, Theorem3.6. The immediate application
pairs two covariant derivatives using the original geometric HS pairing. This
module proves only the pointwise contraction, not the variational PDE or any
elliptic estimate.
-/

open Bundle Manifold Module
open scoped Manifold ContDiff Topology BigOperators
noncomputable section

namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Contract a genuine bilinear pairing in the original nonorthonormal coordinate frame. -/
public theorem sum_bilinear_coordinate_contraction (g : SmoothMetric M) (p : M)
    {z : Plane} (hz : z ∈ (extChartAt model p).target) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    let x := (extChartAt model p).symm z
    ∀ (b : OrthonormalBasis (Fin 2) ℝ (TangentSpace model x))
      (P : F →L[ℝ] F →L[ℝ] ℝ)
      (D₁ D₂ : TangentSpace model x →L[ℝ] F),
      (∑ r : Fin 2, P (D₁ (b r)) (D₂ (b r))) =
        ∑ i : Fin 2, ∑ j : Fin 2, coordinateMetricInverse g p z i j *
          P (D₁ (coordinateFrame p i x)) (D₂ (coordinateFrame p j x)) := by
  let _g : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  let x := (extChartAt model p).symm z
  intro b P D₁ D₂
  let B : TangentSpace model x →L[ℝ] TangentSpace model x →L[ℝ] ℝ :=
    ((P.comp D₁).flip.comp D₂).flip
  let L : TangentSpace model x →ₗ[ℝ] TangentSpace model x :=
    (InnerProductSpace.toDual ℝ (TangentSpace model x)).symm.toLinearEquiv.toLinearMap.comp
      B.toLinearMap
  have hL (v w : TangentSpace model x) : inner ℝ (L v) w = P (D₁ v) (D₂ w) := by
    exact InnerProductSpace.toDual_symm_apply
  have hdiag (v : TangentSpace model x) : inner ℝ v (L v) = P (D₁ v) (D₂ v) := by
    rw [real_inner_comm]
    exact hL v v
  have htrace := trace_coordinateFrame g p hz L
  rw [LinearMap.trace_eq_sum_inner L b] at htrace
  simpa only [hdiag, hL] using htrace

end CriticalPoint
