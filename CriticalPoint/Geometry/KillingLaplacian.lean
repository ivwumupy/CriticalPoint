module

public import CriticalPoint.Geometry.KillingDivergence
public import CriticalPoint.Geometry.GradientInner
public import CriticalPoint.Geometry.HessianDivergence
public import CriticalPoint.Geometry.EndomorphismProductDivergence
import CriticalPoint.Geometry.Hessian
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Tactic.Linarith

/-!
# Actual local Killing differentiation commutes with the Laplacian

For a globally smooth real function f and an actual Killing field X on an open
set U, the actual Laplacian of Xf equals X applied to the actual Laplacian of f
at every point of U. No global smoothness of X or Xf, flow, or preservation
hypothesis is imposed. All Riemannian, norm, gradient and connection data are
those of the caller.

The actual metric-gradient rule, Hessian symmetry and Killing skewness give
grad(Xf) = Hess(f) X - (LC X) grad(f) at each point of U. This genuine germ,
not a pointwise identity substituted under a derivative, transfers local
smoothness to grad(Xf). Apply actual connection locality and addition to
Hess(f) X = grad(Xf) + (LC X) grad(f), then take the two genuine endomorphism
product traces. The Hessian divergence is grad(Delta f) + K grad(f); the
correct derivative/output divergence of LC X is +K X. Real metric symmetry
cancels these curvature terms, and cyclic trace cancels the two composition
terms. Unconditional scalar Riesz duality identifies the remaining derivative.

Source role: standard local Killing--Laplace--Beltrami commutation in the BCS
no-local-Killing input to Gu--Yau, Theorem 1.2. This does not prove X(K)=0,
curvature-invariant preservation without its additional hypotheses, or genericity.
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

local instance killingLaplacianMetricC1 : IsContMDiffRiemannianBundle model 1 Plane
    (fun x : M ↦ TangentSpace model x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

local notation "∇" => CovariantDerivative.leviCivitaConnection model M

private lemma killingLaplacian_gradient
    (f : M → ℝ) (hf : ContMDiff model 𝓘(ℝ, ℝ) ∞ f)
    (X : ∀ y : M, TangentSpace model y) {U : Set M} (hU : IsOpen U)
    (hKill : IsKillingOn X U) {x : M} (hx : x ∈ U) :
    gradient (fun y ↦ mvfderiv model f y (X y)) x =
      hessian f x (X x) - ∇ X x (gradient f x) := by
  have hX := hKill.1.contMDiffAt (hU.mem_nhds hx)
  have hscalar : (fun y ↦ mvfderiv model f y (X y)) =
      (fun y ↦ inner ℝ (gradient f y) (X y)) := by
    funext y
    exact (show inner ℝ (gradient f y) (X y) = mvfderiv model f y (X y) from
      InnerProductSpace.toDual_symm_apply).symm
  rw [hscalar, gradient_inner_eq_adjoint (gradient f) X (gradient_contMDiff f hf x) hX]
  change (hessian f x).adjoint (X x) + (∇ X x).adjoint (gradient f x) = _
  apply ext_inner_right ℝ
  intro v
  rw [inner_add_left, inner_sub_left, adjoint_inner_left, adjoint_inner_left]
  linarith [hessian_inner_comm f hf x (X x) v, hKill.2 x hx (gradient f x) v]

/-- Actual local Killing differentiation commutes with the scalar Laplacian.
Only f is globally smooth; X is required to be Killing on the given open set. -/
theorem laplacian_mvfderiv_of_isKillingOn
    (f : M → ℝ) (hf : ContMDiff model 𝓘(ℝ, ℝ) ∞ f)
    (X : ∀ y : M, TangentSpace model y) {U : Set M} (hU : IsOpen U)
    (hKill : IsKillingOn X U) {x : M} (hx : x ∈ U) :
    laplacian (fun y ↦ mvfderiv model f y (X y)) x =
      mvfderiv model (laplacian f) x (X x) := by
  let φ : M → ℝ := fun y ↦ mvfderiv model f y (X y)
  let A : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y := fun y ↦ ∇ X y
  let P : ∀ y : M, TangentSpace model y := fun y ↦ hessian f y (X y)
  let B : ∀ y : M, TangentSpace model y := fun y ↦ A y (gradient f y)
  have hX := hKill.1.contMDiffAt (hU.mem_nhds hx)
  have hH := hessian_contMDiff f hf x
  have hA := leviCivita_hom_contMDiffAt X hX
  have hg := gradient_contMDiff f hf x
  have hP := hH.clm_bundle_apply hX
  have hB := hA.clm_bundle_apply hg
  have he : ∀ᶠ y in 𝓝 x, gradient φ y = P y - B y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact killingLaplacian_gradient f hf X hU hKill hy
  have hG : ContMDiffAt model model.tangent ∞
      (fun y ↦ (gradient φ y : TangentBundle model M)) x := by
    apply (hP.sub_section hB).congr_of_eventuallyEq
    filter_upwards [he] with y hy
    exact congrArg (fun v : TangentSpace model y ↦ (v : TangentBundle model M)) hy
  have headd : ∀ᶠ y in 𝓝 x, gradient φ y + B y = P y := by
    filter_upwards [he] with y hy
    exact eq_sub_iff_add_eq.mp hy
  have hLC := (∇).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ((hG.add_section hB).mdifferentiableAt (by simp))
    (hP.mdifferentiableAt (by simp)) (by simp) headd
  rw [(∇).isCovariantDerivativeOnUniv.add
    (hG.mdifferentiableAt (by simp)) (hB.mdifferentiableAt (by simp))] at hLC
  have ht := congrArg (fun Q : TangentSpace model x →L[ℝ] TangentSpace model x ↦
    LinearMap.trace ℝ (TangentSpace model x) Q.toLinearMap) hLC
  rw [ContinuousLinearMap.toLinearMap_add, map_add] at ht
  change laplacian φ x + LinearMap.trace ℝ (TangentSpace model x) (∇ B x).toLinearMap =
    LinearMap.trace ℝ (TangentSpace model x) (∇ P x).toLinearMap at ht
  rw [trace_leviCivita_endomorphism_apply A (gradient f)
      (hA.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp)),
    trace_leviCivita_endomorphism_apply (hessian f) X
      (hH.mdifferentiableAt (by simp)) (hX.mdifferentiableAt (by simp))] at ht
  change laplacian φ x +
      (inner ℝ (endomorphismDivergence A x) (gradient f x) +
        LinearMap.trace ℝ (TangentSpace model x) ((A x).comp (hessian f x)).toLinearMap) =
      inner ℝ (endomorphismDivergence (hessian f) x) (X x) +
        LinearMap.trace ℝ (TangentSpace model x) ((hessian f x).comp (A x)).toLinearMap at ht
  have hcycle : LinearMap.trace ℝ (TangentSpace model x)
      ((hessian f x).comp (A x)).toLinearMap =
      LinearMap.trace ℝ (TangentSpace model x) ((A x).comp (hessian f x)).toLinearMap :=
    LinearMap.trace_mul_comm ℝ (hessian f x).toLinearMap (A x).toLinearMap
  have hdA := endomorphismDivergence_leviCivita_of_isKillingOn X hU hKill hx
  rw [endomorphismDivergence_hessian f hf x, hdA, inner_add_left,
    real_inner_smul_left, real_inner_smul_left, hcycle] at ht
  have hswap : inner ℝ (X x) (gradient f x) = inner ℝ (gradient f x) (X x) :=
    real_inner_comm _ _
  have hdual : inner ℝ (gradient (laplacian f) x) (X x) =
      mvfderiv model (laplacian f) x (X x) := InnerProductSpace.toDual_symm_apply
  rw [hswap, hdual] at ht
  change laplacian φ x = mvfderiv model (laplacian f) x (X x)
  linarith only [ht]

end CriticalPoint
