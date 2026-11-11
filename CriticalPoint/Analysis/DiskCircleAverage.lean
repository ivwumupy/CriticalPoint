module

public import CriticalPoint.Analysis.HarmonicKernel
public import CriticalPoint.Analysis.ZeroCircularFlux
import Mathlib.Tactic

/-! Disk and circle averages in Proposition 6.9 of Gu–Yau. -/

public section
open MeasureTheory Metric Real Set

namespace CriticalPoint

theorem integral_angle_eq_circleAverage (f : ℂ → ℝ) (r : ℝ) :
    (∫ t in Ioo (-π) π, f (Complex.polarCoord.symm (r, t))) =
      (2 * π) * circleAverage f 0 r := by
  have heq (t : ℝ) : Complex.polarCoord.symm (r, t) = circleMap 0 r t := by
    simp [Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, mul_add]
  simp_rw [heq]
  rw [circleAverage_eq_integral_add (-π),
    intervalIntegral.integral_comp_add_right (fun t ↦ f (circleMap 0 r t)) (-π),
    show (0 : ℝ) + -π = -π by ring, show 2 * π + -π = π by ring,
    ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (neg_le_self pi_pos.le), smul_eq_mul]
  field_simp

theorem disk_polar_formula {f : ℂ → ℝ} {R : ℝ} (hR : 0 < R)
    (hf : IntegrableOn f (ball 0 R) volume) :
    IntervalIntegrable (fun r ↦ r * ((2 * π) * circleAverage f 0 r)) volume 0 R ∧
    (∫ z in ball (0 : ℂ) R, f z) = ∫ r in 0..R, r * ((2 * π) * circleAverage f 0 r) := by
  let S := Ioo 0 R ×ˢ Ioo (-π) π
  have hsub : S ⊆ polarCoord.target := fun p hp ↦ ⟨hp.1.1, hp.2⟩
  have hp := (integrable_complex_polar ((integrable_indicator_iff measurableSet_ball).2 hf)).mono_set hsub
  have hp' : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 * f (Complex.polarCoord.symm p)) S volume := by
    apply hp.congr_fun _ (measurableSet_Ioo.prod measurableSet_Ioo)
    intro p hp
    have hz : Complex.polarCoord.symm p ∈ ball 0 R := by
      simpa [mem_ball_iff_norm, Complex.norm_polarCoord_symm, abs_of_pos hp.1.1] using hp.1.2
    simp only [indicator_of_mem hz]
  have heval (r : ℝ) : (∫ θ in Ioo (-π) π, r * f (Complex.polarCoord.symm (r, θ))) =
      r * ((2 * π) * circleAverage f 0 r) := by
    rw [integral_const_mul, integral_angle_eq_circleAverage]
  rw [Measure.volume_eq_prod] at hp'
  constructor
  · apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hR.le).2
    change IntegrableOn _ (Ioo 0 R ×ˢ Ioo (-π) π) _ at hp'
    rw [IntegrableOn, ← Measure.prod_restrict] at hp'
    unfold IntegrableOn
    simpa only [heval] using hp'.integral_prod_left
  · rw [integral_disk_eq_polar, Measure.volume_eq_prod, setIntegral_prod _ hp',
      intervalIntegral.integral_of_le hR.le, integral_Ioc_eq_integral_Ioo]
    simp only [heval]

private theorem disk_average_scaled {f : ℂ → ℝ} {R : ℝ} (hR : 0 < R)
    (hf : IntegrableOn f (ball 0 R) volume) :
    let A := fun t ↦ t * circleAverage f 0 (R * t)
    IntervalIntegrable A volume 0 1 ∧
      (∫ z in ball (0 : ℂ) R, f z) / (π * R ^ 2) = 2 * ∫ t in 0..1, A t := by
  obtain ⟨hi, heq⟩ := disk_polar_formula hR hf
  let g := fun r ↦ r * ((2 * π) * circleAverage f 0 r)
  let A := fun t ↦ t * circleAverage f 0 (R * t)
  have hg (t : ℝ) : g (R * t) = (R * (2 * π)) * A t := by dsimp [g, A]; ring
  have hc : R * (2 * π) ≠ 0 := by positivity
  have hi' : IntervalIntegrable (fun t ↦ g (R * t)) volume 0 1 := by
    simpa only [zero_div, div_self hR.ne'] using hi.comp_mul_left (c := R)
  have hA : IntervalIntegrable A volume 0 1 := by
    have h := hi'.const_mul (R * (2 * π))⁻¹
    have hx (x : ℝ) : (R * (2 * π))⁻¹ * g (R * x) = A x := by
      rw [hg, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    simpa only [hx] using h
  refine ⟨hA, ?_⟩
  change (∫ z in ball (0 : ℂ) R, f z) / (π * R ^ 2) = 2 * ∫ t in 0..1, A t
  have hs := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) g R
  simp only [hg, smul_eq_mul, mul_zero, mul_one, intervalIntegral.integral_const_mul] at hs
  rw [heq, ← hs]
  field_simp

/-- Compare the two disk averages by comparing their circular means at each
common fraction of the two radii. -/
theorem diskAverage_le_of_scaled_circleAverage_le {f : ℂ → ℝ} {r R : ℝ}
    (hr : 0 < r) (hR : 0 < R) (hfr : IntegrableOn f (ball 0 r) volume)
    (hfR : IntegrableOn f (ball 0 R) volume)
    (hc : ∀ t ∈ Ioo (0 : ℝ) 1, circleAverage f 0 (R * t) ≤ circleAverage f 0 (r * t)) :
    (∫ z in ball (0 : ℂ) R, f z) / (π * R ^ 2) ≤
      (∫ z in ball (0 : ℂ) r, f z) / (π * r ^ 2) := by
  obtain ⟨hir, her⟩ := disk_average_scaled hr hfr
  obtain ⟨hiR, heR⟩ := disk_average_scaled hR hfR
  rw [her, heR]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hiR hir
  intro t ht
  exact mul_le_mul_of_nonneg_left (hc t ht) ht.1.le

/-- Decreasing circular means imply decreasing disk means for a locally
integrable function on the complex plane. -/
theorem diskAverage_antitone_of_circleAverage_antitone {f : ℂ → ℝ}
    (hf : ∀ R > 0, IntegrableOn f (ball 0 R) volume)
    (hc : AntitoneOn (circleAverage f 0) (Ioi 0)) :
    AntitoneOn (fun R : ℝ ↦ (∫ z in ball (0 : ℂ) R, f z) / (π * R ^ 2)) (Ioi 0) := by
  intro r hr R hR hrR
  apply diskAverage_le_of_scaled_circleAverage_le hr hR (hf r hr) (hf R hR)
  intro t ht
  exact hc (mul_pos hr ht.1) (mul_pos hR ht.1) (mul_le_mul_of_nonneg_right hrR ht.1.le)

end CriticalPoint
