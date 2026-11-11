module

public import CriticalPoint.Geometry.HessianSmoothness
public import CriticalPoint.Geometry.EndomorphismTraceSmoothness

/-!
# Smoothness of the actual Laplacian

The actual Laplace–Beltrami operator sends a globally C-infinity real function
on the existing smooth Riemannian surface to a globally C-infinity function.
All tangent norms, the Levi-Civita Hessian, and its canonical linear trace are
the original ones; no coordinate Laplacian or new metric is introduced.

At each point, actual Hessian Hom-bundle smoothness supplies precisely the
input to actual fiberwise trace smoothness. That trace is definitionally the
existing Laplacian. Pointwise assembly gives the global result without an
assumed scalar-regularity statement or an additional local instance.

Source: standard smooth Laplace–Beltrami calculus underlying Gu–Yau, §2.
Together with smoothness of the actual Gaussian curvature, this supplies the
regularity of Delta-K and its gradient/norm-square invariants. Preservation
under Killing fields and geometric perturbation remain separate results.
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

/-- The actual Laplacian of a globally smooth scalar function is globally smooth. -/
theorem laplacian_contMDiff (u : M → ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) :
    ContMDiff model 𝓘(ℝ, ℝ) ∞ (laplacian u) := by
  intro x
  exact contMDiffAt_trace_endomorphism (hessian u) (hessian_contMDiff u hu x)

end CriticalPoint
