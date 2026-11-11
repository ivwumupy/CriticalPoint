module

public import CriticalPoint.Geometry.CurvatureTensor
public import CriticalPoint.Algebra.SurfaceCurvature
import CriticalPoint.Geometry.CurvatureMetric

/-!
# Gaussian curvature of the actual surface metric

Define `gaussianCurvature x` from the actual Levi-Civita curvature tensor by
`⟪R(b 0,b 1)(b 1), b 0⟫`, where `b` is a chosen orthonormal basis of the actual
metric on the tangent fiber. The basis is obtained from `stdOrthonormalBasis`
by the proved tangent finrank equality to two; no replacement Euclidean metric
or additional dimension hypothesis is used. This is a pointwise choice, not an
assumed global smooth frame or an orientation.

The principal theorem identifies the actual tensor with
`R(v,w)z = K • (⟪w,z⟫ • v - ⟪v,z⟫ • w)`. To derive its symmetries rather than
assume them, extend each tangent vector to an actual section that is C-infinity
at the point. The tensor's proved evaluation theorem transfers the existing
curvature swap and metric-skew laws to the fiber. The proved two-dimensional
curvature classification then gives the formula for the defined coefficient.

The sign is the standard positive convention `R(b 0,b 1)(b 1) = K • b 0`.
There is no arbitrary curvature tensor, assumed Gauss coefficient, classification
premise, Bianchi identity, compactness, or global regularity hypothesis on the
extension fields. Smoothness of `gaussianCurvature` is not asserted here; the
curvature-evaluation regularity needed for it is a separate result.

Source: Gu–Yau, `critical-points.pdf`, §2, the Gaussian-curvature term in the
standard-sign surface Bochner calculus.
-/

@[expose] public section

open Bundle FiberBundle
open scoped Manifold ContDiff

noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

private def gaussianBasis (x : M) : OrthonormalBasis (Fin 2) ℝ (TangentSpace model x) := by
  have hdim : Module.finrank ℝ (TangentSpace model x) = 2 := by
    change Module.finrank ℝ Plane = 2
    simp [Plane]
  exact (stdOrthonormalBasis ℝ (TangentSpace model x)).reindex (finCongr hdim)

/-- Gaussian curvature of the actual metric, defined by its actual curvature tensor. -/
@[no_expose] def gaussianCurvature (x : M) : ℝ :=
  let b := gaussianBasis x
  inner ℝ (curvatureTensor x (b 0) (b 1) (b 1)) (b 0)

private lemma gaussian_tensor_extension_eval (x : M) (v w z : TangentSpace model x) :
    curvatureTensor x v w z = curvature (FiberBundle.extend Plane v)
      (FiberBundle.extend Plane w) (FiberBundle.extend Plane z) x := by
  simpa only [FiberBundle.extend_apply_self] using curvatureTensor_apply
    (FiberBundle.extend Plane v) (FiberBundle.extend Plane w) (FiberBundle.extend Plane z)
    (FiberBundle.contMDiffAt_extend model Plane v)
    (FiberBundle.contMDiffAt_extend model Plane w)
    (FiberBundle.contMDiffAt_extend model Plane z)

private lemma gaussian_tensor_swap (x : M) (v w z : TangentSpace model x) :
    curvatureTensor x v w z = -curvatureTensor x w v z := by
  rw [gaussian_tensor_extension_eval x v w z, gaussian_tensor_extension_eval x w v z]
  exact curvature_swap (FiberBundle.extend Plane v)
    (FiberBundle.extend Plane w) (FiberBundle.extend Plane z) x

private lemma gaussian_tensor_metric_skew (x : M) (v w z t : TangentSpace model x) :
    inner ℝ (curvatureTensor x v w z) t = -inner ℝ z (curvatureTensor x v w t) := by
  rw [gaussian_tensor_extension_eval x v w z, gaussian_tensor_extension_eval x v w t]
  simpa only [FiberBundle.extend_apply_self] using curvature_inner_skew
    (FiberBundle.extend Plane v) (FiberBundle.extend Plane w)
    (FiberBundle.extend Plane z) (FiberBundle.extend Plane t)
    (FiberBundle.contMDiffAt_extend model Plane v)
    (FiberBundle.contMDiffAt_extend model Plane w)
    (FiberBundle.contMDiffAt_extend model Plane z)
    (FiberBundle.contMDiffAt_extend model Plane t)

/-- The actual surface curvature tensor has the Gauss form for its canonical coefficient. -/
theorem curvatureTensor_eq_gauss_form (x : M) (v w z : TangentSpace model x) :
    curvatureTensor x v w z = gaussianCurvature x •
      (inner ℝ w z • v - inner ℝ v z • w) := by
  exact surface_curvature_eq_gauss_form (gaussianBasis x) (curvatureTensor x)
    (gaussian_tensor_swap x) (gaussian_tensor_metric_skew x) v w z

end CriticalPoint
