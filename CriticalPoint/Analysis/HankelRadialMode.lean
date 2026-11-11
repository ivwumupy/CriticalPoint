module

public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! Radial profiles and angular modes for the Hankel transform in Lemma A.5. -/

@[expose] public noncomputable section
open MeasureTheory Set Complex
open scoped ENNReal

namespace CriticalPoint

/-- The measure `r dr` on the positive real axis. -/
def hankelMeasure : Measure ℝ :=
  ((volume : Measure ℝ).restrict (Ioi 0)).withDensity ENNReal.ofReal

/-- Lift a profile on the positive axis to one angular mode of the plane. -/
def radialLift (k : ℤ) (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  exp (↑((k : ℝ) * z.arg) * I) * f ‖z‖

/-- The integral transform with the normalization of (A.9). -/
def hankelTransform (k : ℤ) (f : ℝ → ℂ) (r : ℝ) : ℂ :=
  ∫ ρ in Ioi (0 : ℝ), (ρ : ℂ) * besselJ k (↑(r * ρ)) * f ρ

@[simp] theorem norm_radialLift (k : ℤ) (f : ℝ → ℂ) (z : ℂ) :
    ‖radialLift k f z‖ = ‖f ‖z‖‖ := by simp [radialLift, norm_exp]

/-- The angular integral contributes the full circumference factor in radial coordinates. -/
theorem lintegral_radial {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z : ℂ, F ‖z‖ = ENNReal.ofReal (2 * Real.pi) * ∫⁻ r, F r ∂hankelMeasure := by
  rw [← Complex.lintegral_comp_polarCoord_symm (fun z ↦ F ‖z‖)]
  simp only [Complex.norm_polarCoord_symm, smul_eq_mul, polarCoord_target, Measure.volume_eq_prod]
  rw [setLIntegral_prod _ (by fun_prop)]
  simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
  rw [hankelMeasure, lintegral_withDensity_eq_lintegral_mul _ ENNReal.measurable_ofReal hF,
    ← lintegral_const_mul _ (ENNReal.measurable_ofReal.mul hF)]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro r hr
  simp only [Pi.mul_apply]
  rw [abs_of_pos hr]
  rw [show Real.pi - -Real.pi = 2 * Real.pi by ring]
  ac_rfl

theorem map_norm_hankelMeasure :
    (volume : Measure ℂ).map norm = ENNReal.ofReal (2 * Real.pi) • hankelMeasure := by
  apply Measure.ext_of_lintegral
  intro F hF
  rw [lintegral_map hF measurable_norm, lintegral_smul_measure]
  exact lintegral_radial hF

end CriticalPoint
