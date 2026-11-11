module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith

/-!
# A genuine ball-average bound at the center

A real function on the complex plane, integrable on a positive-radius ball and
truly Lipschitz on its closed ball, has center norm bounded by its actual average
norm on the open ball plus the Lipschitz constant times the radius.

The pointwise Lipschitz estimate gives `‖u c‖ ≤ ‖u y‖ + L * R` throughout the
ball. Its actual Lebesgue volume is positive and finite. Integrating this genuine
inequality over the restricted volume, and dividing by the positive real volume,
proves the result. Constants are integrated only on the finite ball, never on the
whole plane; no alternate normalized measure or assumed mean bound is used.

Source: the elementary Lipschitz-plus-average estimate. It bounds the centers of
genuine Lipschitz mollifications before Arzelà–Ascoli in the weak-gradient
representative construction. It concerns actual function values, not arbitrary
point values of an L1 equivalence class.
-/

public section

open MeasureTheory Set Metric

noncomputable section
namespace CriticalPoint

/-- Control the actual center value by the actual ball norm-average and Lipschitz error. -/
theorem norm_center_le_average_norm_add_of_lipschitzOnWith
    {u : ℂ → ℝ} {c : ℂ} {R : ℝ} {L : NNReal}
    (hR : 0 < R) (hu : IntegrableOn u (ball c R) volume)
    (hLip : LipschitzOnWith L u (closedBall c R)) :
    ‖u c‖ ≤ (∫ y in ball c R, ‖u y‖ ∂volume) / volume.real (ball c R) +
      (L : ℝ) * R := by
  have hfinite : volume (ball c R) ≠ ⊤ := measure_ball_ne_top
  have hpositive : 0 < volume (ball c R) := Metric.measure_ball_pos volume c hR
  have hreal : 0 < volume.real (ball c R) :=
    ENNReal.toReal_pos (ne_of_gt hpositive) hfinite
  have hpoint (y : ℂ) (hy : y ∈ ball c R) : ‖u c‖ ≤ ‖u y‖ + (L : ℝ) * R := by
    have hc : c ∈ closedBall c R := by
      simpa only [mem_closedBall, dist_self] using hR.le
    have hdist : ‖u c - u y‖ ≤ (L : ℝ) * dist c y := by
      simpa only [dist_eq_norm] using hLip.dist_le_mul c hc y (ball_subset_closedBall hy)
    have hcy : dist c y ≤ R := by
      simpa only [dist_comm] using (mem_ball.mp hy).le
    have hbound := hdist.trans (mul_le_mul_of_nonneg_left hcy L.2)
    have htriangle := norm_sub_norm_le (u c) (u y)
    linarith
  have hcInt : IntegrableOn (fun _ : ℂ ↦ ‖u c‖) (ball c R) volume :=
    integrableOn_const hfinite
  have hLRInt : IntegrableOn (fun _ : ℂ ↦ (L : ℝ) * R) (ball c R) volume :=
    integrableOn_const hfinite
  have hint := setIntegral_mono_on hcInt (hu.norm.add hLRInt) measurableSet_ball hpoint
  simp only [Pi.add_apply] at hint
  rw [setIntegral_const, integral_add hu.norm hLRInt, setIntegral_const] at hint
  simp only [smul_eq_mul] at hint
  apply (sub_le_iff_le_add).mp
  apply (le_div_iff₀ hreal).mpr
  nlinarith [hint]

end CriticalPoint
