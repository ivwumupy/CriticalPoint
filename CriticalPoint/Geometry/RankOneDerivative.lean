module

public import CriticalPoint.Geometry.EndomorphismDerivative
import Mathlib.Tactic.Module

/-!
# Covariant derivative of a locally represented rank-one endomorphism

If Q is locally n ⊗ n, its actual endomorphism covariant derivative is
(∇_X n) ⊗ n + n ⊗ (∇_X n). The principal theorem uses the actual
endomorphismDerivative and requires Q and n to be bundle differentiable only
at the evaluation point. The representation is an eventual identity near that
point. Neither a unit-length condition nor global regularity is required.

Extend the input tangent vector by the bundle's differentiable local section.
The evaluation formula for the genuine Hom derivative and connection locality
reduce to differentiating inner(n,Y) n. Leibniz and metric compatibility give
the two desired terms, while the contribution involving ∇_X Y cancels against
Q(∇_X Y). The direction vector needs no chosen differentiable field.

This is the rank-one differentiation used in Gu–Yau, `critical-points.pdf`,
§5.3, Proposition 5.5. Contracting this identity in the actual metric yields
the subsequent projection-divergence formula; no divergence balance or frame
equation is assumed or proved here.
-/

@[expose] public section
open Bundle Filter
open scoped Manifold ContDiff Topology
noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]
local instance rankOneDerivativeMetricC1 : IsContMDiffRiemannianBundle model 1 Plane
    (fun x : M ↦ TangentSpace model x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
local notation "∇" => CovariantDerivative.leviCivitaConnection model M

/-- Differentiate an actual local rank-one representation, without a unit premise. -/
theorem endomorphismDerivative_rankOne
    (Q : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y)
    (n : ∀ y : M, TangentSpace model y) {x : M}
    (hQ : MDifferentiableAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane))
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y (Q y)) x)
    (hn : MDifferentiableAt model model.tangent (fun y ↦ (n y : TangentBundle model M)) x)
    (hrep : ∀ᶠ y in 𝓝 x, ∀ z, Q y z = inner ℝ (n y) z • n y)
    (X₀ Y₀ : TangentSpace model x) :
    endomorphismDerivative Q x X₀ Y₀ =
      inner ℝ (∇ n x X₀) Y₀ • n x + inner ℝ (n x) Y₀ • ∇ n x X₀ := by
  let Y : ∀ y : M, TangentSpace model y := FiberBundle.extend Plane Y₀
  have hY : MDifferentiableAt model model.tangent (fun y ↦ (Y y : TangentBundle model M)) x :=
    FiberBundle.mdifferentiableAt_extend model Plane Y₀
  have hYx : Y x = Y₀ := FiberBundle.extend_apply_self Plane Y₀
  let f : M → ℝ := fun y ↦ inner ℝ (n y) (Y y)
  have hf : MDifferentiableAt model 𝓘(ℝ, ℝ) f x := hn.inner_bundle hY
  have hQY := hQ.clm_bundle_apply hY
  have hprod := hf.smul_section hn
  have he : (fun y ↦ Q y (Y y)) =ᶠ[𝓝 x] (fun y ↦ f y • n y) := by
    filter_upwards [hrep] with y hy
    exact hy (Y y)
  have hcov := (∇).isCovariantDerivativeOnUniv.congr_of_eventuallyEq hQY hprod (by simp) he
  have hinner : mvfderiv model f x X₀ =
      inner ℝ (∇ n x X₀) Y₀ + inner ℝ (n x) (∇ Y x X₀) := by
    simpa only [FiberBundle.extend_apply_self, hYx] using
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection model (M := M)).mvfderiv_inner_eq
        (FiberBundle.extend Plane X₀) hn hY
  have heval := endomorphismDerivative_apply Q hQ Y hY X₀
  rw [hYx] at heval
  rw [heval, hcov]
  change ∇ (f • n) x X₀ - Q x (∇ Y x X₀) = _
  rw [(∇).isCovariantDerivativeOnUniv.leibniz hn hf]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  rw [hinner, hrep.self_of_nhds]
  dsimp only [f]
  rw [hYx]
  module

end CriticalPoint
