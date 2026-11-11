module

public import CriticalPoint.Geometry.HessianDivergence
public import CriticalPoint.Geometry.EnergyGradient
public import CriticalPoint.Algebra.EndomorphismHessian
import CriticalPoint.Geometry.EndomorphismProductDivergence
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The actual surface energy Laplacian

For an eigenfunction of minus the actual Laplacian, the energy
`E = ‖gradient u‖² + lam * u²` satisfies
`laplacian E = 2 * gaussianCurvature * ‖gradient u‖² - 4 * det (hessian u)`.
The spectral parameter can be any real number. All gradients, Hessians,
traces and norms use the original ambient smooth Riemannian metric; neither
positivity, regularity of zero, nor a volume or Morse hypothesis is needed.

First differentiate the proved energy-gradient field identity using the
actual Levi-Civita addition and Leibniz rules. The genuine endomorphism
product-divergence formula and a rank-one trace give the energy Laplacian in
terms of Hessian divergence, `tr(H²)`, and the two spectral terms. The actual
Hessian-divergence identity supplies the positive Gaussian-curvature term.
Differentiating the global eigenfunction equation by scalar derivative
locality and metric duality gives `gradient (laplacian u) = -lam • gradient u`.
Finally, trace the two-dimensional Cayley–Hamilton identity
`(H + (lam*u) • id) ∘ H = -det(H) • id`: its trace is
`tr(H²) + lam*u*laplacian u = -2*det(H)`. These cancellations prove the result.
No endomorphism operator norm is substituted for a trace or tensor norm.

Source: Gu–Yau, `critical-points.pdf`, §2.1, Eq. (2.5) (extraction lines
104–117). This pointwise identity also holds at critical points. The weighted
integrated identity and the full paper theorems remain separate results.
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

local instance energyLaplacianMetricC1 : IsContMDiffRiemannianBundle model 1 Plane
    (fun x : M ↦ TangentSpace model x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

local notation "∇" => CovariantDerivative.leviCivitaConnection model M

private theorem energyLaplacian_via_hessian_product (u : M → ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (lam : ℝ) (x : M) :
    laplacian (fun y ↦ energy lam (u y) (gradient u y)) x =
      2 * (inner ℝ (endomorphismDivergence (hessian u) x) (gradient u x) +
        LinearMap.trace ℝ (TangentSpace model x)
          ((hessian u x).comp (hessian u x)).toLinearMap +
        lam * u x * laplacian u x + lam * ‖gradient u x‖ ^ 2) := by
  have hdu := hu.mdifferentiableAt (x := x) (by simp)
  have hdg := (gradient_contMDiff u hu).mdifferentiableAt (x := x) (by simp)
  have hdH := (hessian_contMDiff u hu).mdifferentiableAt (x := x) (by simp)
  have hdHg := hdH.clm_bundle_apply hdg
  have hdf : MDifferentiableAt model 𝓘(ℝ, ℝ) (fun y ↦ lam * u y) x := by
    simpa only [Pi.mul_def] using (mdifferentiableAt_const (c := lam)).mul hdu
  have hdfg := hdf.smul_section hdg
  have hdsum := mdifferentiableAt_add_section hdHg hdfg
  have hproduct : LinearMap.trace ℝ (TangentSpace model x)
        (∇ (fun y ↦ hessian u y (gradient u y)) x).toLinearMap =
      inner ℝ (endomorphismDivergence (hessian u) x) (gradient u x) +
        LinearMap.trace ℝ (TangentSpace model x)
          ((hessian u x).comp (hessian u x)).toLinearMap :=
    trace_leviCivita_endomorphism_apply (hessian u) (gradient u) hdH hdg
  have hgrad : gradient (fun y ↦ energy lam (u y) (gradient u y)) =
      (2 : ℝ) • ((fun y ↦ hessian u y (gradient u y)) +
        (fun y ↦ lam * u y) • gradient u) := by
    funext y
    exact gradient_energy u hu lam y
  have hLC : ∇ (gradient (fun y ↦ energy lam (u y) (gradient u y))) x =
      (2 : ℝ) • (∇ (fun y ↦ hessian u y (gradient u y)) x +
        ((lam * u x) • hessian u x +
          (mvfderiv model (fun y ↦ lam * u y) x).smulRight (gradient u x))) := by
    rw [hgrad, (∇).isCovariantDerivativeOnUniv.smul_const (2 : ℝ) hdsum,
      (∇).isCovariantDerivativeOnUniv.add hdHg hdfg,
      (∇).isCovariantDerivativeOnUniv.leibniz hdg hdf]
    rfl
  change LinearMap.trace ℝ (TangentSpace model x)
    (∇ (gradient (fun y ↦ energy lam (u y) (gradient u y))) x).toLinearMap = _
  rw [hLC]
  change LinearMap.trace ℝ (TangentSpace model x)
    ((2 : ℝ) • ((∇ (fun y ↦ hessian u y (gradient u y)) x).toLinearMap +
      ((lam * u x) • (hessian u x).toLinearMap +
        (mvfderiv model (fun y ↦ lam * u y) x).toLinearMap.smulRight (gradient u x)))) = _
  rw [map_smul, map_add, map_add, map_smul, LinearMap.trace_smulRight, hproduct]
  change 2 * (_ + (lam * u x * laplacian u x +
    mvfderiv model (fun y ↦ lam * u y) x (gradient u x))) = _
  have hnorm : mvfderiv model u x (gradient u x) = ‖gradient u x‖ ^ 2 := by
    rw [← InnerProductSpace.toDual_symm_apply]
    exact real_inner_self_eq_norm_sq _
  rw [mvfderiv_fun_mul (mdifferentiableAt_const (c := lam)) hdu, mvfderiv_const]
  simp only [add_apply, smul_apply, zero_apply, smul_eq_mul, mul_zero, add_zero, hnorm]
  ring

/-- The genuine eigenfunction energy Laplacian, with positive Gaussian-curvature
coefficient and the canonical Hessian determinant; no positivity hypothesis is needed. -/
theorem laplacian_energy_of_isEigenfunction
    (u : M → ℝ) (lam : ℝ) (hu : IsEigenfunction u lam) (x : M) :
    laplacian (fun y ↦ energy lam (u y) (gradient u y)) x =
      2 * gaussianCurvature x * ‖gradient u x‖ ^ 2 -
        4 * LinearMap.det ((hessian u x).toLinearMap) := by
  have hlap : laplacian u = fun y ↦ (-lam) * u y := by
    funext y
    simpa only [neg_neg, neg_mul] using congrArg (fun r : ℝ ↦ -r) (hu.2.2 y)
  have hg : gradient (laplacian u) x = (-lam) • gradient u x := by
    apply ext_inner_right ℝ
    intro v
    have hleft : inner ℝ (gradient (laplacian u) x) v =
        mvfderiv model (laplacian u) x v := InnerProductSpace.toDual_symm_apply
    have hright : inner ℝ (gradient u x) v = mvfderiv model u x v :=
      InnerProductSpace.toDual_symm_apply
    rw [hleft, real_inner_smul_left, hright, hlap,
      mvfderiv_fun_mul mdifferentiableAt_const ((hu.1 x).mdifferentiableAt (by simp))]
    simp only [mvfderiv_const, smul_zero, add_zero, smul_apply, smul_eq_mul]
  have hdim : Module.finrank ℝ (TangentSpace model x) = 2 := by
    change Module.finrank ℝ Plane = 2
    simp [Plane]
  have hCH := shifted_endomorphism_comp hdim (hessian u x).toLinearMap
    lam (u x) (congrFun hlap x)
  have htr := congrArg (LinearMap.trace ℝ (TangentSpace model x)) hCH
  rw [LinearMap.add_comp, LinearMap.smul_comp, LinearMap.id_comp,
    map_add, map_smul, map_smul, LinearMap.trace_id, hdim] at htr
  change LinearMap.trace ℝ (TangentSpace model x)
      ((hessian u x).comp (hessian u x)).toLinearMap + lam * u x * laplacian u x =
    (-LinearMap.det ((hessian u x).toLinearMap)) * 2 at htr
  rw [energyLaplacian_via_hessian_product u hu.1 lam x,
    endomorphismDivergence_hessian u hu.1 x, hg]
  simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  linear_combination 2 * htr

end CriticalPoint
