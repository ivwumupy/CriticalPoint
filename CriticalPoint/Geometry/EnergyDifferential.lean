module

public import CriticalPoint.Geometry.Energy
public import CriticalPoint.Geometry.Gradient
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Ring

/-!
# Differential and smoothness of surface energy

For a smooth real function `u`, its energy is
`energy lam (u x) (gradient u x) = ‖gradient u x‖² + lam * (u x)²`.
The theorem `mvfderiv_energy` computes its actual scalar manifold differential
on a tangent vector `v`, using the existing Levi-Civita Hessian. No
eigenfunction equation, Hessian symmetry, or positivity assumption is needed.

The smooth gradient theorem and smooth bundle inner products first give
`energy_contMDiff`. Levi-Civita metric compatibility differentiates the
squared gradient length; evaluating its vector-field formula on an extension
of `v` gives twice the inner product of `hessian u x v` with `gradient u x`.
The remaining term follows from the scalar sum and product rules.
Finally, `log_energy_contMDiff` combines smooth energy with its proved
positivity when `lam > 0` and zero is a regular value of `u`.

Source: Gu–Yau, §2.1, Eq. (2.3). The principal theorem is the scalar-covector
version of that equation. Turning it into the displayed gradient identity
requires Hessian symmetry separately; this module does not assume it.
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

local instance energyDifferentialMetricC1 : IsContMDiffRiemannianBundle model 1 Plane
    (fun x : M ↦ TangentSpace model x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

/-- The energy of a smooth function is smooth, for every real parameter `lam`. -/
theorem energy_contMDiff (u : M → ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (lam : ℝ) :
    ContMDiff model 𝓘(ℝ, ℝ) ∞ (fun x ↦ energy lam (u x) (gradient u x)) := by
  have hg := gradient_contMDiff u hu
  simpa only [energy, real_inner_self_eq_norm_sq, pow_two, Pi.add_def, Pi.mul_def] using
    (hg.inner_bundle hg).add ((contMDiff_const (c := lam)).mul (hu.mul hu))

/-- The scalar differential of energy, using metric compatibility but neither
Hessian symmetry nor an eigenfunction equation. -/
theorem mvfderiv_energy (u : M → ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u)
    (lam : ℝ) (x : M) (v : TangentSpace model x) :
    mvfderiv model (fun y ↦ energy lam (u y) (gradient u y)) x v =
      2 * inner ℝ (hessian u x v) (gradient u x) +
        2 * lam * u x * mvfderiv model u x v := by
  have hdu := hu.mdifferentiableAt (x := x) (by simp)
  have hdu2 : MDifferentiableAt model 𝓘(ℝ, ℝ) (fun y : M ↦ u y * u y) x := by
    simpa only [Pi.mul_def] using hdu.mul hdu
  have hpotential : MDifferentiableAt model 𝓘(ℝ, ℝ)
      (fun y : M ↦ lam * (u y * u y)) x := by
    simpa only [Pi.mul_def] using (mdifferentiableAt_const (c := lam)).mul hdu2
  have hdg := (gradient_contMDiff u hu).mdifferentiableAt (x := x) (by simp)
  have hsq : mvfderiv model (fun y ↦ inner ℝ (gradient u y) (gradient u y)) x v =
      2 * inner ℝ (hessian u x v) (gradient u x) := by
    have hcompat := CovariantDerivative.isMetricCompatible_leviCivitaConnection (M := M) model
    have h := hcompat.mvfderiv_inner_eq (FiberBundle.extend Plane v) hdg hdg
    simpa only [FiberBundle.extend_apply_self, hessian,
      real_inner_comm (gradient u x), two_mul] using h
  simp only [energy]
  simp_rw [← real_inner_self_eq_norm_sq]
  simp only [pow_two]
  rw [mvfderiv_fun_add (hdg.inner_bundle hdg) hpotential,
    mvfderiv_fun_mul (mdifferentiableAt_const (c := lam)) hdu2,
    mvfderiv_fun_mul hdu hdu, mvfderiv_const]
  simp only [add_apply, smul_apply, zero_apply, smul_eq_mul, mul_zero, add_zero, hsq]
  ring

/-- The logarithmic energy is smooth when `lam > 0` and zero is a regular value. -/
theorem log_energy_contMDiff (u : M → ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u)
    {lam : ℝ} (hlam : 0 < lam) (hreg : ZeroIsRegular u) :
    ContMDiff model 𝓘(ℝ, ℝ) ∞ (fun x ↦ Real.log (energy lam (u x) (gradient u x))) := by
  intro x
  exact (Real.contDiffAt_log.mpr (energy_pos_on_surface hlam hreg x).ne').comp_contMDiffAt
    (f := fun y : M ↦ energy lam (u y) (gradient u y)) (energy_contMDiff u hu lam x)

end CriticalPoint
