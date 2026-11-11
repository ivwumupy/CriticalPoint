module

public import CriticalPoint.Geometry.KillingLaplacian
public import CriticalPoint.Geometry.Energy
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Local Killing invariance passes through the Laplacian

Let f be globally smooth and X be an actual Killing field on an open set U.
If Xf vanishes on a genuine neighborhood of x in U, then X(Delta f) vanishes
at x. The input is a scalar zero germ, not just a zero value at x. No global
regularity of X or Xf, flow or compactness is required. The metric, tangent
norms, gradient and Laplace--Beltrami operator remain the caller's.

The proved `laplacian_mvfderiv_of_isKillingOn` reduces the result to
Delta(Xf)=0. Neighborhood idempotence first gives constant scalar germs at
nearby points; native derivative locality and actual Riesz duality then give
a gradient-zero germ. Differentiability of the actual zero section transfers
to this gradient at x. Actual connection germ congruence and the zero-section
rule make its Hessian and trace vanish. In particular, no unproved Laplacian
locality or globally smooth Xf premise is used. The commutation module's same
C1 proof certificate is reused; no data instance is replaced.

Source role: closure of scalar Killing invariants under the Laplace--Beltrami
operator in the Beig--Chrusciel--Schoen invariant obstruction underlying
Gu--Yau, Theorem 1.2. With actual Gaussian-curvature preservation this yields
the K/Delta-K obstruction. Neither density of independent invariants nor
metric genericity is asserted here.
-/

@[expose] public section

open Bundle Filter Set ContinuousLinearMap VectorField
open scoped Manifold ContDiff Topology

noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

attribute [local instance] killingLaplacianMetricC1
local notation "∇" => CovariantDerivative.leviCivitaConnection model M

/-- A true local zero germ of Xf implies X(Delta f)=0 for an actual local Killing field. -/
theorem mvfderiv_laplacian_eq_zero_of_isKillingOn
    (f : M → ℝ) (hf : ContMDiff model 𝓘(ℝ, ℝ) ∞ f)
    (X : ∀ y : M, TangentSpace model y) {U : Set M} (hU : IsOpen U)
    (hKill : IsKillingOn X U) {x : M} (hx : x ∈ U)
    (hzero : ∀ᶠ y in 𝓝 x, mvfderiv model f y (X y) = 0) :
    mvfderiv model (laplacian f) x (X x) = 0 := by
  let φ : M → ℝ := fun y ↦ mvfderiv model f y (X y)
  have hn : ∀ᶠ y in 𝓝 x, φ =ᶠ[𝓝 y] (fun _ : M ↦ (0 : ℝ)) :=
    eventually_eventually_nhds.mpr hzero
  have hg : ∀ᶠ y in 𝓝 x, gradient φ y = 0 := by
    filter_upwards [hn] with y hy
    have hd : mfderiv model 𝓘(ℝ, ℝ) φ y = 0 := by
      simpa only [mfderiv_const, ContinuousLinearMap.comp_zero] using
        hy.mfderiv_eq (I := model) (I' := 𝓘(ℝ, ℝ))
    exact (gradient_eq_zero_iff φ y).mpr hd
  have hz : MDifferentiableAt model model.tangent
      (fun y : M ↦ ((0 : TangentSpace model y) : TangentBundle model M)) x :=
    mdifferentiableAt_zeroSection ..
  have hdg : MDifferentiableAt model model.tangent
      (fun y ↦ (gradient φ y : TangentBundle model M)) x := by
    apply hz.congr_of_eventuallyEq
    filter_upwards [hg] with y hy
    exact congrArg (fun v : TangentSpace model y ↦ (v : TangentBundle model M)) hy
  have hLC := (∇).isCovariantDerivativeOnUniv.congr_of_eventuallyEq hdg hz (by simp) hg
  have hLap : laplacian φ x = 0 := by
    change LinearMap.trace ℝ (TangentSpace model x) (∇ (gradient φ) x).toLinearMap = 0
    rw [hLC]
    change LinearMap.trace ℝ (TangentSpace model x)
      (∇ (0 : ∀ y : M, TangentSpace model y) x).toLinearMap = 0
    rw [(∇).isCovariantDerivativeOnUniv.zero (x := x)]
    simp only [ContinuousLinearMap.toLinearMap_zero, map_zero]
  exact (laplacian_mvfderiv_of_isKillingOn f hf X hU hKill hx).symm.trans hLap

end CriticalPoint
