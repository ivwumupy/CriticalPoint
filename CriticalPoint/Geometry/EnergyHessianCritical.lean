module

public import CriticalPoint.Geometry.EnergyGradient
public import CriticalPoint.Algebra.EndomorphismHessian
import CriticalPoint.Geometry.HessianSmoothness
import CriticalPoint.Geometry.EndomorphismDerivative

/-!
# The energy Hessian at a critical point of an eigenfunction

For an actual eigenfunction and an actual critical point, the Hessian of
`energy lam (u y) (gradient u y)` is `(-2 * det (hessian u x)) • id`.
All derivatives, norms, and the determinant are the existing geometric and
canonical linear-map operations. No Morse condition, regular-zero condition,
positive eigenvalue, curvature identity, or compactness is required.

Differentiate the genuine energy-gradient formula using the Levi-Civita
constant-scalar, sum and Leibniz rules. The induced endomorphism derivative
identifies the derivative of `hessian u (gradient u)`. The actual differential
vanishes at a critical point, hence so does its metric-Riesz gradient: both
product-rule terms containing that gradient vanish. This leaves
`2 • (H ∘ H + (lam * u x) • H)`. The actual eigenfunction equation supplies
the trace of H; canonical two-dimensional Cayley–Hamilton makes it the stated
scalar identity endomorphism. The original ambient metric is used throughout.

Source: Gu–Yau, `critical-points.pdf`, Proposition 2.2, Eq. (2.7). This is the
intrinsic linear coefficient for `gradient E` at the critical point. It does
not assume or construct geodesic normal coordinates, a Taylor expansion,
nondegeneracy, boundary arclength, or the final weighted flux integral.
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

local instance energyHessianCriticalMetricC1 : IsContMDiffRiemannianBundle model 1 Plane
    (fun x : M ↦ TangentSpace model x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

local notation "∇" => CovariantDerivative.leviCivitaConnection model M

/-- The actual energy Hessian at an eigenfunction's critical point is the scalar
endomorphism with coefficient minus twice the canonical Hessian determinant. -/
theorem hessian_energy_at_critical (u : M → ℝ) (lam : ℝ)
    (hu : IsEigenfunction u lam) {x : M} (hx : x ∈ criticalSet u) :
    hessian (fun y ↦ energy lam (u y) (gradient u y)) x =
      (-2 * LinearMap.det (hessian u x).toLinearMap) •
        ContinuousLinearMap.id ℝ (TangentSpace model x) := by
  have hg0 : gradient u x = 0 := (gradient_eq_zero_iff u x).mpr hx
  have hdu := hu.1.mdifferentiableAt (x := x) (by simp)
  have hdg := (gradient_contMDiff u hu.1).mdifferentiableAt (x := x) (by simp)
  have hdH := (hessian_contMDiff u hu.1).mdifferentiableAt (x := x) (by simp)
  have hdHg := hdH.clm_bundle_apply hdg
  have hdf : MDifferentiableAt model 𝓘(ℝ, ℝ) (fun y ↦ lam * u y) x := by
    simpa only [Pi.mul_def] using (mdifferentiableAt_const (c := lam)).mul hdu
  have hdfg := hdf.smul_section hdg
  have hdsum := mdifferentiableAt_add_section hdHg hdfg
  have hgrad : gradient (fun y ↦ energy lam (u y) (gradient u y)) =
      (2 : ℝ) • ((fun y ↦ hessian u y (gradient u y)) +
        (fun y ↦ lam * u y) • gradient u) := by
    funext y
    exact gradient_energy u hu.1 lam y
  have hLC : ∇ (gradient (fun y ↦ energy lam (u y) (gradient u y))) x =
      (2 : ℝ) • (∇ (fun y ↦ hessian u y (gradient u y)) x +
        ((lam * u x) • hessian u x +
          (mvfderiv model (fun y ↦ lam * u y) x).smulRight (gradient u x))) := by
    rw [hgrad, (∇).isCovariantDerivativeOnUniv.smul_const (2 : ℝ) hdsum,
      (∇).isCovariantDerivativeOnUniv.add hdHg hdfg,
      (∇).isCovariantDerivativeOnUniv.leibniz hdg hdf]
    rfl
  have hHg : ∇ (fun y ↦ hessian u y (gradient u y)) x =
      (hessian u x).comp (hessian u x) := by
    ext v
    simpa only [hg0, map_zero, zero_add, ContinuousLinearMap.comp_apply, hessian] using
      (eq_sub_iff_add_eq.mp
        (endomorphismDerivative_apply (hessian u) hdH (gradient u) hdg v)).symm
  have hdim : Module.finrank ℝ (TangentSpace model x) = 2 := by
    change Module.finrank ℝ Plane = 2
    simp [Plane]
  have ht : LinearMap.trace ℝ (TangentSpace model x) (hessian u x).toLinearMap =
      -lam * u x := by
    have he := hu.2.2 x
    change -(LinearMap.trace ℝ (TangentSpace model x) (hessian u x).toLinearMap) =
      lam * u x at he
    linarith
  change ∇ (gradient (fun y ↦ energy lam (u y) (gradient u y))) x = _
  rw [hLC]
  ext v
  have hc := congrArg (fun A : TangentSpace model x →ₗ[ℝ] TangentSpace model x ↦ A v)
    (shifted_endomorphism_comp hdim (hessian u x).toLinearMap lam (u x) ht)
  change hessian u x (hessian u x v) + (lam * u x) • hessian u x v =
    (-LinearMap.det (hessian u x).toLinearMap) • v at hc
  simp only [hHg, hg0, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, smul_zero, add_zero]
  rw [hc, smul_smul]
  congr 1
  ring

end CriticalPoint
