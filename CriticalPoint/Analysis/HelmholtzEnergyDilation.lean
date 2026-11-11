module

public import CriticalPoint.Analysis.DilatedEnergyWeight
public import CriticalPoint.Analysis.LogarithmicMeanGrowth
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Tactic

/-! The Helmholtz dilation and mean-zero normalization in §6.2. -/

@[expose] public noncomputable section
open Metric Real Filter Set MeasureTheory
open scoped Topology ContDiff

namespace CriticalPoint

def helmholtzEnergy (U : ℂ → ℝ) (x : ℂ) : ℝ := U x ^ 2 + ‖fderiv ℝ U x‖ ^ 2

/-- Dilate the argument by `R` and adjust the amplitude so the energy logarithm
is centered on the unit disk. -/
def helmholtzDilation (U : ℂ → ℝ) (R : ℝ) (x : ℂ) : ℝ :=
  (exp (-diskMean (fun z ↦ log (helmholtzEnergy U z)) R / 2) / R) * U (R • x)

theorem helmholtzDilation_equation (U : ℂ → ℝ) (hU : ContDiff ℝ ∞ U)
    (hEq : ∀ x, -Laplacian.laplacian U x = U x) (R : ℝ) (x : ℂ) :
    -Laplacian.laplacian (helmholtzDilation U R) x = R ^ 2 * helmholtzDilation U R x := by
  let c := exp (-diskMean (fun z ↦ log (helmholtzEnergy U z)) R / 2) / R
  let W (z : ℂ) := U (R • z)
  have hW : ContDiff ℝ ∞ W := hU.comp (contDiff_id.const_smul R)
  have hΔ : Laplacian.laplacian W x = R ^ 2 * Laplacian.laplacian U (R • x) := by
    simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane, W,
      iteratedFDeriv_comp_const_smul R (hU.of_le (by simp) : ContDiff ℝ 2 U),
      smul_apply, smul_eq_mul, mul_add]
  change -Laplacian.laplacian (c • W) x = R ^ 2 * (c * U (R • x))
  rw [InnerProductSpace.laplacian_smul c (hW.contDiffAt.of_le (by simp)), hΔ, smul_eq_mul]
  linear_combination c * R ^ 2 * hEq (R • x)

/-- The energy with eigenvalue `R²` after dilation, including its zero set. -/
theorem helmholtzDilation_energy (U : ℂ → ℝ) (hU : Differentiable ℝ U)
    {R : ℝ} (hR : 0 < R) (x : ℂ) :
    R ^ 2 * helmholtzDilation U R x ^ 2 + ‖fderiv ℝ (helmholtzDilation U R) x‖ ^ 2 =
      exp (-diskMean (fun z ↦ log (helmholtzEnergy U z)) R) * helmholtzEnergy U (R • x) := by
  let m := diskMean (fun z ↦ log (helmholtzEnergy U z)) R
  let b := exp (-m / 2)
  have hd : fderiv ℝ (helmholtzDilation U R) x = b • fderiv ℝ U (R • x) := by
    have hf : DifferentiableAt ℝ (fun z : ℂ ↦ U (R • z)) x :=
      (hU (R • x)).comp x (differentiableAt_id.const_smul R)
    change fderiv ℝ (fun z : ℂ ↦ (b / R) * U (R • z)) x = _
    rw [fderiv_const_mul hf,
      fderiv_comp_smul, smul_smul, div_mul_cancel₀ b hR.ne']
  have hb : exp (-m) = b ^ 2 := by rw [show -m = -m / 2 + (-m / 2) by ring, exp_add]; ring
  change R ^ 2 * ((b/R) * U (R • x)) ^ 2 + _ = exp (-m) * _
  rw [hd, hb, norm_smul, Real.norm_eq_abs, abs_of_pos (show 0 < b from exp_pos _)]
  unfold helmholtzEnergy
  field_simp

/-- The actual logarithm agrees with its centered pullback wherever the energy
is positive. This records the exceptional set of the totalized logarithm. -/
theorem log_helmholtzDilation_energy (U : ℂ → ℝ) (hU : Differentiable ℝ U)
    {R : ℝ} (hR : 0 < R) {x : ℂ} (hx : helmholtzEnergy U (R • x) ≠ 0) :
    log (R ^ 2 * helmholtzDilation U R x ^ 2 + ‖fderiv ℝ (helmholtzDilation U R) x‖ ^ 2) =
      log (helmholtzEnergy U (R • x)) - diskMean (fun z ↦ log (helmholtzEnergy U z)) R := by
  rw [helmholtzDilation_energy U hU hR, log_mul (exp_ne_zero _) hx, log_exp]
  ring

end CriticalPoint
