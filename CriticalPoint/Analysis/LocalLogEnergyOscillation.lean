module

public import CriticalPoint.Defs
public import CriticalPoint.Analysis.WeightedGradientAbsorptionLp
import CriticalPoint.Analysis.FiniteCoverL1Poincare
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic

/-! Endpoint absorption of the local Lorentzian estimate in Proposition 6.3. -/

public section
open MeasureTheory Set Metric Filter
open scoped ENNReal Topology ContDiff

namespace CriticalPoint

/-- A compact-domain Sobolev inequality and uniform translated Lorentzian
estimates give an explicit uniform bound on the centered second moment. -/
theorem local_logEnergy_gradient_and_centered_moments {K : Set Plane} (hK : IsCompact K)
    {f : Plane → ℝ} (hf : ContinuousOn f K) (hDf : ContinuousOn (fderiv ℝ f) K)
    {C S : ℝ} (hC : 0 < C) (hS : 0 < S)
    (hsob : √(∫ x in K, (f x - ⨍ y in K, f y) ^ 2) ≤ S * ∫ x in K, ‖fderiv ℝ f x‖)
    (hweight : ∀ H > 0, ∀ m : ℝ,
      (∫ x in K, ‖fderiv ℝ f x‖ ^ 2 / (H ^ 2 + (f x - m) ^ 2)) ≤ C * Real.pi / H) :
    (∫ x in K, ‖fderiv ℝ f x‖) ≤ 4 * Real.pi * C * S * (volume.real K) ^ (1 / 2 : ℝ) ∧
    (∫ x in K, (f x - ⨍ y in K, f y) ^ 2) ≤
      (4 * Real.pi * C * S ^ 2 * (volume.real K) ^ (1 / 2 : ℝ)) ^ 2 := by
  let μ := (volume : Measure Plane).restrict K
  let : IsFiniteMeasure μ := ⟨by simpa only [μ, Measure.restrict_apply_univ] using hK.measure_lt_top⟩
  let v (x : Plane) := f x - ⨍ y in K, f y
  let A (x : Plane) := ‖fderiv ℝ f x‖
  have hm (F : Plane → ℝ) (hc : ContinuousOn F K) (p : ℝ≥0∞) : MemLp F p μ := by
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc
    exact MemLp.of_bound (hc.aestronglyMeasurable hK.measurableSet) B
      ((ae_restrict_mem hK.measurableSet).mono fun x hx ↦ hB x hx)
  have hv := hm v (hf.sub continuousOn_const) 2
  have hA := hm A hDf.norm 1
  have norm_v : lpNorm v 2 μ = √(∫ x in K, v x ^ 2) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hv.aestronglyMeasurable]
    simp [μ, Real.sqrt_eq_rpow, Real.norm_eq_abs, sq_abs]
  have norm_A : lpNorm A 1 μ = ∫ x in K, A x := by
    rw [lpNorm_one_eq_integral_norm hA.aestronglyMeasurable]
    simp [A, μ]
  let H := 4 * Real.pi * C * S ^ 2
  have hH : 0 < H := by dsimp [H]; positivity
  let B (x : Plane) := A x / √(H ^ 2 + v x ^ 2)
  have hB : MemLp B 2 μ := hm B (hDf.norm.div (Real.continuous_sqrt.comp_continuousOn
    (continuousOn_const.add ((hf.sub continuousOn_const).pow 2))) (fun _ _ ↦ by
      apply (Real.sqrt_pos.mpr _).ne'; positivity)) 2
  have hi : (∫ x, B x ^ 2 ∂μ) ≤ C * Real.pi / H := by
    have hp (x : Plane) : 0 ≤ H ^ 2 + v x ^ 2 := by positivity
    simpa only [B, div_pow, Real.sq_sqrt (hp _)] using hweight H hH (⨍ y in K, f y)
  have hs : lpNorm v 2 μ ≤ S * lpNorm A 1 μ := by rw [norm_v, norm_A]; exact hsob
  have ha := weighted_gradient_absorption_lp μ 1 le_rfl (by norm_num) A v C S hC hS
  norm_num only [mul_one, sub_self, show (2:ℝ) - 1 = 1 by norm_num, div_one,
    ENNReal.ofReal_one, ENNReal.ofReal_ofNat] at ha
  obtain ⟨hg, h⟩ := ha hA hv hs hB hi
  refine ⟨?_, ?_⟩
  · simpa only [norm_A, μ, measureReal_restrict_apply_univ] using hg
  rw [norm_v] at h
  have hn : 0 ≤ ∫ x in K, v x ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  simpa only [Real.sq_sqrt hn, μ, measureReal_restrict_apply_univ] using hpow

/-- The centered second-moment bound from the endpoint absorption estimate. -/
theorem local_logEnergy_centered_second_moment {K : Set Plane} (hK : IsCompact K)
    {f : Plane → ℝ} (hf : ContinuousOn f K) (hDf : ContinuousOn (fderiv ℝ f) K)
    {C S : ℝ} (hC : 0 < C) (hS : 0 < S)
    (hsob : √(∫ x in K, (f x - ⨍ y in K, f y) ^ 2) ≤ S * ∫ x in K, ‖fderiv ℝ f x‖)
    (hweight : ∀ H > 0, ∀ m : ℝ,
      (∫ x in K, ‖fderiv ℝ f x‖ ^ 2 / (H ^ 2 + (f x - m) ^ 2)) ≤ C * Real.pi / H) :
    (∫ x in K, (f x - ⨍ y in K, f y) ^ 2) ≤
      (4 * Real.pi * C * S ^ 2 * (volume.real K) ^ (1 / 2 : ℝ)) ^ 2 :=
  (local_logEnergy_gradient_and_centered_moments hK hf hDf hC hS hsob hweight).2

/-- Transfer the centered second moment on an enclosing compact set to the
centered first moment on a disk. -/
theorem disk_centered_first_moment_of_second_moment {K : Set Plane} (hK : IsCompact K)
    {R : ℝ} (hR : 0 < R) (hsub : ball (0 : Plane) R ⊆ K)
    {f : Plane → ℝ} (hf : ContinuousOn f K) (m B : ℝ)
    (hB : (∫ x in K, (f x - m) ^ 2) ≤ B) :
    (∫ x in ball (0 : Plane) R, |f x - ⨍ y in ball (0 : Plane) R, f y|) ≤
      2 * (volume.real K + B) := by
  let D := ball (0 : Plane) R
  let μ := (volume : Measure Plane).restrict D
  let : IsFiniteMeasure μ := ⟨by simpa only [μ, Measure.restrict_apply_univ] using
    (show (volume : Measure Plane) D < ⊤ from measure_ball_lt_top)⟩
  have hvol : 0 < μ.real univ := by
    rw [show μ.real univ = volume.real D from measureReal_restrict_apply_univ _]
    exact ENNReal.toReal_pos (measure_ball_pos volume _ hR).ne' measure_ball_ne_top
  have hi : Integrable f μ := (hf.integrableOn_compact (μ := volume) hK).mono_set hsub
  have h₁ := finiteCover_mean_change μ f hi hvol m
  rw [average_eq, smul_eq_mul, ← div_eq_inv_mul]
  change (∫ x, |f x - (∫ y, f y ∂μ) / μ.real univ| ∂μ) ≤ _
  apply h₁.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have ha : ContinuousOn (fun x ↦ |f x - m|) K := (hf.sub continuousOn_const).abs
  have hc : ContinuousOn (fun x ↦ (f x - m)^2) K := (hf.sub continuousOn_const).pow 2
  calc
    (∫ x, |f x - m| ∂μ) ≤ ∫ x in K, |f x - m| :=
      setIntegral_mono_set (ha.integrableOn_compact hK) (.of_forall fun _ ↦ abs_nonneg _) (.of_forall hsub)
    _ ≤ ∫ x in K, 1 + (f x - m)^2 := by
      apply integral_mono (ha.integrableOn_compact hK) ((continuousOn_const.add hc).integrableOn_compact hK)
      intro x
      change |f x - m| ≤ 1 + (f x - m) ^ 2
      nlinarith [sq_nonneg (|f x - m| - 1), sq_abs (f x - m), abs_nonneg (f x - m)]
    _ ≤ volume.real K + B := by
      rw [integral_add (integrableOn_const hK.measure_lt_top.ne)
        (hc.integrableOn_compact hK), setIntegral_const, smul_eq_mul, mul_one]
      linarith

end CriticalPoint
