module

public import CriticalPoint.Geometry.EnergyFluxDivergence
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Tactic.Ring

/-!
# Pointwise weighted energy flux

For the actual eigenfunction energy E and actual flux Y = norm(gradient u)^(-2)
• gradient E, differentiating F(E) • Y yields 2 K F(E) plus the genuine
rank-one correction f' * norm(gradient E)^2 / norm(gradient u)^2. Only
HasDerivAt F f' at the actual E(x) is assumed. The original eigenvalue is
arbitrary, and x is merely outside the actual critical set.

First derive actual point differentiability of Y from smooth energy, the
zero-parameter energy for the squared gradient length, its nonzero value at x,
local inverse smoothness and smoothness of the energy gradient. Native scalar
composition and the guarded Levi-Civita Leibniz rule then give the actual
weighted derivative. Rank-one trace, Riesz duality and the proved unweighted
trace 2K finish the identity on the original Riemannian surface.

Source: Gu–Yau, Section 2, unweighted energy flux; the scalar weighting is
its direct pointwise product-rule consequence for the later energy estimates.
No global Stokes, singular cutoff or integrated weighted estimate is asserted.
-/

open Bundle
open scoped Manifold ContDiff

noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

attribute [local instance] energyFluxDivergenceMetricC1
local notation "∇" => CovariantDerivative.leviCivitaConnection model M

/-- The literal scalar weighting of the actual energy flux. -/
@[expose] public def weightedEnergyFlux (u : M → ℝ) (lam : ℝ) (F : ℝ → ℝ) (x : M) :
    TangentSpace model x :=
  F (energy lam (u x) (gradient u x)) • energyFlux u lam x

private lemma energyFlux_mdifferentiableAt (u : M → ℝ) (lam : ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (x : M) (hx : x ∉ criticalSet u) :
    MDifferentiableAt model model.tangent
      (fun y ↦ (energyFlux u lam y : TangentBundle model M)) x := by
  let E : M → ℝ := fun y ↦ energy lam (u y) (gradient u y)
  let a : M → ℝ := fun y ↦ ‖gradient u y‖ ^ 2
  have hg : gradient u x ≠ 0 := by
    intro h
    exact hx ((gradient_eq_zero_iff u x).mp h)
  have ha : a x ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hg)
  have hE : ContMDiff model 𝓘(ℝ, ℝ) ∞ E := energy_contMDiff u hu lam
  have hA : ContMDiff model 𝓘(ℝ, ℝ) ∞ a := by
    simpa only [a, energy, zero_mul, add_zero] using energy_contMDiff u hu 0
  have hdinv := ((hA x).inv₀ ha).mdifferentiableAt (by simp)
  have hdg := (gradient_contMDiff E hE x).mdifferentiableAt (by simp)
  exact hdinv.smul_section hdg

omit [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private lemma mvfderiv_scalar_weight (E : M → ℝ) (x : M)
    (hE : MDifferentiableAt model 𝓘(ℝ, ℝ) E x) (F : ℝ → ℝ) (f' : ℝ)
    (hF : HasDerivAt F f' (E x)) (v : TangentSpace model x) :
    mvfderiv model (fun y ↦ F (E y)) x v = f' * mvfderiv model E x v := by
  change mvfderiv model (F ∘ E) x v = _
  rw [mvfderiv_comp x hF.differentiableAt.mdifferentiableAt hE]
  simp only [ContinuousLinearMap.comp_apply, mvfderiv_eq_fderiv]
  change fderiv ℝ F (E x) (mvfderiv model E x v) = _
  rw [hF.hasFDerivAt.fderiv]
  change mvfderiv model E x v * f' = f' * mvfderiv model E x v
  exact mul_comm _ _

omit [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private lemma energyFlux_pairing (u : M → ℝ) (lam : ℝ) (x : M) :
    mvfderiv model (fun y ↦ energy lam (u y) (gradient u y)) x (energyFlux u lam x) =
      ‖gradient (fun y ↦ energy lam (u y) (gradient u y)) x‖ ^ 2 /
        ‖gradient u x‖ ^ 2 := by
  let E : M → ℝ := fun y ↦ energy lam (u y) (gradient u y)
  have hdual : inner ℝ (gradient E x) (gradient E x) =
      mvfderiv model E x (gradient E x) := InnerProductSpace.toDual_symm_apply
  change mvfderiv model E x ((‖gradient u x‖ ^ 2)⁻¹ • gradient E x) = _
  rw [map_smul, ← hdual, real_inner_self_eq_norm_sq]
  change (‖gradient u x‖ ^ 2)⁻¹ * ‖gradient E x‖ ^ 2 =
    ‖gradient E x‖ ^ 2 / ‖gradient u x‖ ^ 2
  rw [div_eq_mul_inv, mul_comm]

/-- The actual weighted energy flux is differentiable at every noncritical point,
and its actual Levi-Civita trace has the pointwise scalar-chain correction. -/
public theorem mdifferentiableAt_trace_leviCivita_weightedEnergyFlux
    (u : M → ℝ) (lam : ℝ) (hu : IsEigenfunction u lam) (F : ℝ → ℝ) (f' : ℝ)
    (x : M) (hx : x ∉ criticalSet u)
    (hF : HasDerivAt F f' (energy lam (u x) (gradient u x))) :
    MDifferentiableAt model model.tangent
        (fun y ↦ (weightedEnergyFlux u lam F y : TangentBundle model M)) x ∧
      LinearMap.trace ℝ (TangentSpace model x) (∇ (weightedEnergyFlux u lam F) x).toLinearMap =
        2 * gaussianCurvature x * F (energy lam (u x) (gradient u x)) +
          f' * (‖gradient (fun y ↦ energy lam (u y) (gradient u y)) x‖ ^ 2 /
            ‖gradient u x‖ ^ 2) := by
  let E : M → ℝ := fun y ↦ energy lam (u y) (gradient u y)
  have hE : ContMDiff model 𝓘(ℝ, ℝ) ∞ E := energy_contMDiff u hu.1 lam
  have hdE := (hE x).mdifferentiableAt (by simp)
  have hdF : MDifferentiableAt model 𝓘(ℝ, ℝ) (fun y ↦ F (E y)) x :=
    hF.differentiableAt.mdifferentiableAt.comp x hdE
  have hdY := energyFlux_mdifferentiableAt u lam hu.1 x hx
  refine ⟨hdF.smul_section hdY, ?_⟩
  have hLC : ∇ (weightedEnergyFlux u lam F) x =
      F (E x) • ∇ (energyFlux u lam) x +
        (mvfderiv model (fun y ↦ F (E y)) x).smulRight (energyFlux u lam x) :=
    (∇).isCovariantDerivativeOnUniv.leibniz hdY hdF
  rw [hLC]
  change LinearMap.trace ℝ (TangentSpace model x)
      (F (E x) • (∇ (energyFlux u lam) x).toLinearMap +
        (mvfderiv model (fun y ↦ F (E y)) x).toLinearMap.smulRight (energyFlux u lam x)) = _
  rw [map_add, map_smul, LinearMap.trace_smulRight]
  change F (E x) * LinearMap.trace ℝ (TangentSpace model x)
      (∇ (energyFlux u lam) x).toLinearMap +
      mvfderiv model (fun y ↦ F (E y)) x (energyFlux u lam x) = _
  rw [trace_leviCivita_energyFlux u lam hu x hx,
    mvfderiv_scalar_weight E x hdE F f' hF (energyFlux u lam x),
    energyFlux_pairing u lam x]
  ring

end CriticalPoint
