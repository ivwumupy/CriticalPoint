module

public import CriticalPoint.Algebra.EndomorphismHessian
public import CriticalPoint.Geometry.EnergyGradient

/-!
# The geometric energy-gradient pairing

For an actual smooth Laplace–Beltrami eigenfunction, pairing the gradient of
its energy with the gradient of its squared gradient length gives
`-4 * det(hessian u) * ‖gradient u‖²`. This is Gu–Yau,
`critical-points.pdf`, §2.1, Eq. (2.4).

Use the geometric energy-gradient identity with the spectral parameter and
with zero. Self-adjointness moves the Hessian across the inner product. The
actual eigenfunction equation identifies its trace with `-lam * u`, and the
canonical endomorphism Cayley–Hamilton cancellation finishes the calculation.
The determinant is the invariant linear-map determinant, not a chosen matrix
proxy. No Morse, regular-zero, positive-eigenvalue, or curvature hypothesis is
needed. The Bochner and divergence identities are separate later inputs.
-/

@[expose] public section

open Bundle
open scoped Manifold ContDiff

namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

/-- The pointwise energy-gradient pairing for the actual geometric eigenfunction. -/
theorem energy_gradient_pairing (u : M → ℝ) (lam : ℝ)
    (hu : IsEigenfunction u lam) (x : M) :
    inner ℝ (gradient (fun y ↦ energy lam (u y) (gradient u y)) x)
        (gradient (fun y ↦ ‖gradient u y‖ ^ 2) x) =
      -4 * LinearMap.det (hessian u x).toLinearMap * ‖gradient u x‖ ^ 2 := by
  have hdim : Module.finrank ℝ (TangentSpace model x) = 2 := by
    change Module.finrank ℝ Plane = 2
    simp [Plane]
  have ht : LinearMap.trace ℝ (TangentSpace model x) (hessian u x).toLinearMap =
      -lam * u x := by
    have he := hu.2.2 x
    change -(LinearMap.trace ℝ (TangentSpace model x) (hessian u x).toLinearMap) =
      lam * u x at he
    linarith
  have hc := congrArg (fun A : TangentSpace model x →ₗ[ℝ] TangentSpace model x ↦
      A (gradient u x))
    (shifted_endomorphism_comp hdim (hessian u x).toLinearMap lam (u x) ht)
  change hessian u x (hessian u x (gradient u x)) +
      (lam * u x) • hessian u x (gradient u x) =
        (-LinearMap.det (hessian u x).toLinearMap) • gradient u x at hc
  have hpair : inner ℝ
      (hessian u x (gradient u x) + (lam * u x) • gradient u x)
      (hessian u x (gradient u x)) =
        (-LinearMap.det (hessian u x).toLinearMap) * ‖gradient u x‖ ^ 2 := by
    rw [← hessian_inner_comm u hu.1]
    rw [map_add, map_smul, hc]
    simp only [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
  have hnorm : gradient (fun y ↦ ‖gradient u y‖ ^ 2) x =
      (2 : ℝ) • hessian u x (gradient u x) := by
    simpa only [energy, zero_mul, add_zero, zero_smul] using gradient_energy u hu.1 0 x
  rw [gradient_energy u hu.1, hnorm]
  simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real, hpair]
  ring

end CriticalPoint
