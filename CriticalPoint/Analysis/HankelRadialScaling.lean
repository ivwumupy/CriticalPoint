module

public import CriticalPoint.Analysis.HankelRadialMode
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-! Dilation of the radial measure used in the Hankel isometry. -/

public section
open MeasureTheory Set
open scoped ENNReal
namespace CriticalPoint

/-- The radial measure on the positive half-line has scaling dimension two. -/
theorem map_hankelMeasure_mul_left {a : ℝ} (ha : 0 < a) :
    hankelMeasure.map (a * ·) = ENNReal.ofReal ((a ^ 2)⁻¹) • hankelMeasure := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  have hpre : (fun x : ℝ ↦ a * x) ⁻¹' Ioi 0 = Ioi 0 := by
    ext x
    simp [ha]
  have hmap : μ.map (a * ·) = ENNReal.ofReal a⁻¹ • μ := by
    change ((volume : Measure ℝ).restrict (Ioi 0)).map _ = _
    rw [← hpre, ← Measure.restrict_map (measurable_const_mul a) measurableSet_Ioi,
      Real.map_volume_mul_left ha.ne', abs_of_pos (inv_pos.mpr ha), Measure.restrict_smul]
  ext s hs
  rw [Measure.map_apply (measurable_const_mul a) hs, Measure.smul_apply, hankelMeasure,
    withDensity_apply _ ((measurable_const_mul a) hs), withDensity_apply _ hs, smul_eq_mul]
  change (∫⁻ x in (a * ·) ⁻¹' s, ENNReal.ofReal x ∂μ) = _
  calc
    _ = ∫⁻ x in (a * ·) ⁻¹' s, ENNReal.ofReal (a⁻¹ * (a * x)) ∂μ := by
      simp [ha.ne']
    _ = ∫⁻ y in s, ENNReal.ofReal (a⁻¹ * y) ∂(μ.map (a * ·)) := by
      rw [Measure.restrict_map (measurable_const_mul a) hs, lintegral_map (by fun_prop)
        (measurable_const_mul a)]
    _ = _ := by
      rw [hmap, Measure.restrict_smul, lintegral_smul_measure]
      simp_rw [ENNReal.ofReal_mul (inv_nonneg.mpr ha.le)]
      rw [lintegral_const_mul _ (by fun_prop)]
      simp only [smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le),
        ← sq, inv_pow]
      rfl

/-- Change of variables for nonnegative radial integrands. -/
theorem lintegral_hankelMeasure_dilation {a : ℝ} (ha : 0 < a)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ r, f (a * r) ∂hankelMeasure) =
      ENNReal.ofReal ((a ^ 2)⁻¹) * ∫⁻ r, f r ∂hankelMeasure := by
  rw [← lintegral_map hf (measurable_const_mul a), map_hankelMeasure_mul_left ha,
    lintegral_smul_measure, smul_eq_mul]

end CriticalPoint
