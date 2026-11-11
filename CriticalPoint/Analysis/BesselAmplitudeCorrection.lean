module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-! The angular amplitude estimate used in Gu–Yau, Lemma A.1. -/

public noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology Interval

namespace CriticalPoint

private theorem analytic_divided_difference {f : ℝ → ℝ} (hf : ∀ t, AnalyticAt ℝ f t)
    (t : ℝ) : AnalyticAt ℝ (dslope f 0) t := by
  by_cases ht : t = 0
  · subst t
    obtain ⟨p, hp⟩ := hf 0
    exact hp.has_fpower_series_dslope_fslope.analyticAt
  · have hs : AnalyticAt ℝ (fun y ↦ (f y - f 0) / y) t :=
      ((hf t).sub analyticAt_const).div analyticAt_id ht
    apply hs.congr
    filter_upwards [isOpen_ne.mem_nhds ht] with y hy
    simp [dslope_of_ne f hy, slope, div_eq_inv_mul]

/-- Replacing `cos(mt)` by `cos(t/2)` in the stationary-phase integral costs at
most a constant times `1/r`, uniformly in the phase offset. -/
theorem bessel_amplitude_correction (m : ℝ) :
    ∃ C : ℝ, ∀ r > 0, ∀ θ : ℝ,
      |∫ t in (0 : ℝ)..π/2,
        (cos (m*t) - cos (t/2)) * cos (r * cos t - θ)| ≤ C / r := by
  let b := π / 2
  have hb : 0 ≤ b := by dsimp [b]; positivity
  let A (t : ℝ) := cos (m*t) - cos (t/2)
  let q (t : ℝ) := dslope A 0 t / sinc t
  have hA (t : ℝ) : AnalyticAt ℝ A t := by dsimp [A]; fun_prop
  have hq (t : ℝ) (ht : t ∈ [[0,b]]) : AnalyticAt ℝ q t := by
    rw [uIcc_of_le hb] at ht
    have hn : sinc t ≠ 0 := (sinc_pos (by rw [abs_of_nonneg ht.1]; linarith [ht.2,
      show b = π/2 from rfl, pi_pos])).ne'
    apply (analytic_divided_difference hA t).div _ hn
    rw [sinc_eq_dslope]
    exact analytic_divided_difference (fun _ ↦ analyticAt_sin) t
  have hqc : ContinuousOn q [[0,b]] := fun t ht ↦ (hq t ht).continuousAt.continuousWithinAt
  have hqd : ContinuousOn (deriv q) [[0,b]] := fun t ht ↦
    (hq t ht).deriv.continuousAt.continuousWithinAt
  obtain ⟨B,hB⟩ := isCompact_uIcc.exists_bound_of_continuousOn hqd
  refine ⟨|q b| + |q 0| + B * |b - 0|, ?_⟩
  intro r hr θ
  let phase (t : ℝ) := r * cos t - θ
  let v (t : ℝ) := sin (phase t)
  let v' (t : ℝ) := -r * sin t * cos (phase t)
  have hv (t : ℝ) : HasDerivAt v (v' t) t := by
    convert (((hasDerivAt_cos t).const_mul r).sub_const θ).sin using 1
    dsimp [v, v', phase]
    ring
  have hv' : Continuous v' := by dsimp [v', phase]; fun_prop
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hqc (continuous_iff_continuousAt.mpr fun t ↦ (hv t).continuousAt).continuousOn
    (fun t ht ↦ (hq t (mem_Icc_of_Ioo ht)).differentiableAt.hasDerivAt)
    (fun t _ ↦ hv t) hqd.intervalIntegrable (hv'.intervalIntegrable _ _)
  have hprod (t : ℝ) (ht : t ∈ [[0,b]]) : q t * sin t = A t := by
    by_cases hz : t = 0
    · simp [hz,A]
    rw [uIcc_of_le hb] at ht
    have hs : sin t ≠ 0 := (sin_pos_of_pos_of_lt_pi (ht.1.lt_of_ne' hz)
      (by linarith [ht.2, show b = π/2 from rfl, pi_pos])).ne'
    simp [q, dslope_of_ne _ hz, slope, A, sinc_of_ne_zero hz, hs, hz, div_eq_mul_inv,
      mul_comm, mul_left_comm]
  have heq : -r * (∫ t in (0:ℝ)..b, A t * cos (phase t)) =
      ∫ t in (0:ℝ)..b, q t * v' t := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    change -r * (A t * cos (phase t)) = q t * v' t
    rw [← hprod t ht]
    dsimp [v']
    ring
  rw [hparts] at heq
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := b)
    (f := fun t ↦ deriv q t * v t) (C := B) (fun t ht ↦ by
      rw [norm_mul]
      calc ‖deriv q t‖ * ‖v t‖ ≤ ‖deriv q t‖ * 1 :=
             mul_le_mul_of_nonneg_left (abs_sin_le_one _) (norm_nonneg _)
           _ ≤ B := by simpa using hB t (uIoc_subset_uIcc ht))
  have hbd (t : ℝ) : |q t * v t| ≤ |q t| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
  change |∫ t in (0:ℝ)..b, A t * cos (phase t)| ≤ _ / r
  apply (le_div_iff₀ hr).2
  rw [mul_comm, ← abs_of_pos hr, ← abs_neg r, ← abs_mul, heq]
  exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (hbd b) (hbd 0))) hbound)

end CriticalPoint
