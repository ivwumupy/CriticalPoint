module

public import CriticalPoint.Analysis.BesselGeneratingSeries
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! Parseval identities for the integer Bessel modes in Proposition 7.8. -/

public section
noncomputable section
open MeasureTheory Complex AddCircle

namespace CriticalPoint

private abbrev T := AddCircle (1 : ℝ)
private abbrev μ := @haarAddCircle (1 : ℝ) _

private theorem mode_eq (x : T) (m : ℤ) : fourier m x = (toCircle x : ℂ) ^ m := by
  rw [fourier_apply, toCircle_zsmul, Circle.coe_zpow]

private theorem mode_norm (x : T) (m : ℤ) : ‖fourier m x‖ = 1 := Circle.norm_coe _

private theorem parseval_generating (c : ℤ → ℂ) (hc : Summable c)
    (f : C(T, ℂ)) (hs : ∀ x, HasSum (fun m ↦ c m * fourier m x) (f x)) :
    HasSum (fun m ↦ ‖c m‖ ^ 2) (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  have hcoeff (n : ℤ) : fourierCoeff f n = c n := by
    let a (m : ℤ) (x : T) := fourier (-n) x * (c m * fourier m x)
    have ha (m : ℤ) : Integrable (a m) μ := by
      apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
      exact (fourier (-n)).continuous.mul (continuous_const.mul (fourier m).continuous)
    have hnorm : Summable (fun m ↦ ∫ x, ‖a m x‖ ∂μ) := by
      simpa only [a, norm_mul, mode_norm, mul_one, one_mul, integral_const,
        Measure.real, measure_univ, ENNReal.toReal_one, one_smul] using hc.norm
    have h := (hasSum_integral_of_summable_integral_norm ha hnorm)
    have hi (m : ℤ) : (∫ x, a m x ∂μ) = if m = n then c n else 0 := by
      change fourierCoeff (fun x : T ↦ c m * fourier m x) n = _
      rw [fourierCoeff.const_mul, fourierCoeff_fourier]
      by_cases he : m = n <;> simp [he]
    have hf (x : T) : ∑' m, a m x = fourier (-n) x * f x :=
      ((hs x).mul_left _).tsum_eq
    change (∫ x, fourier (-n) x * f x ∂μ) = c n
    simp_rw [← hf, ← h.tsum_eq, hi]
    simp
  have h := hasSum_sq_fourierCoeff (ContinuousMap.toLp (E := ℂ) 2 μ ℂ f)
  simp only [fourierCoeff_toLp, hcoeff] at h
  convert h using 1
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toAEEqFun μ f] with x hx
  simp [hx]

private def generator (r : ℝ) : C(T, ℂ) :=
  ⟨fun x ↦ exp (((r : ℂ) * (toCircle x : ℂ).im) * I), by fun_prop⟩

private theorem series_phase (r : ℝ) (x : T) :
    (r : ℂ) / 2 * ((toCircle x : ℂ) - (toCircle x : ℂ)⁻¹) =
      ((r : ℂ) * (toCircle x : ℂ).im) * I := by
  rw [Complex.inv_eq_conj (Circle.norm_coe _)]
  rw [Complex.sub_conj]
  push_cast
  ring

/-- Parseval on the angular generating series of (A.4). -/
theorem hasSum_besselJ_norm_sq (r : ℝ) : HasSum (fun m : ℤ ↦ ‖besselJ m r‖^2) 1 := by
  have hc := (hasSum_besselJ_generating r 1 one_ne_zero).summable
  have hs (x : T) := hasSum_besselJ_generating r (toCircle x : ℂ) (Circle.coe_ne_zero _)
  have h := parseval_generating _ (by simpa using hc) (generator r) (fun x ↦ by
    simpa only [mode_eq, series_phase, generator, ContinuousMap.coe_mk] using hs x)
  simpa [generator, Complex.norm_exp] using h

/-- Every subcollection of integer Bessel modes has square sum at most one. -/
theorem sum_besselJ_norm_sq_le_one (r : ℝ) (S : Finset ℤ) :
    ∑ m ∈ S, ‖besselJ m r‖^2 ≤ 1 :=
  (hasSum_besselJ_norm_sq r).summable.sum_le_tsum S (fun _ _ ↦ sq_nonneg _) |>.trans_eq
    (hasSum_besselJ_norm_sq r).tsum_eq

private theorem integral_re_sq :
    (∫ x : T, (toCircle x : ℂ).re ^ 2 ∂μ) = 1 / 2 := by
  have hzero : (∫ x : T, fourier 2 x ∂μ) = 0 := by
    have hh := congrFun (fourierCoeff_fourier (T := (1 : ℝ)) 2) 0
    simpa [fourierCoeff, -fourier_apply, fourier_zero] using hh
  have hreal : (∫ x : T, (fourier 2 x).re ∂μ) = 0 := by
    have hI : Integrable (fourier 2) μ :=
      (fourier 2).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact (integral_re hI).trans (congrArg re hzero)
  have heq (x : T) : (toCircle x : ℂ).re ^ 2 = ((fourier 2 x).re + 1) / 2 := by
    rw [mode_eq]
    have hnorm := Complex.sq_norm (toCircle x : ℂ)
    rw [Circle.norm_coe, one_pow] at hnorm
    rw [show (2 : ℤ) = (2 : ℕ) by norm_num, zpow_natCast, pow_two (toCircle x : ℂ), Complex.mul_re]
    dsimp [Complex.normSq] at hnorm
    nlinarith
  simp_rw [heq, integral_div]
  rw [integral_add _ (integrable_const _), hreal]
  · simp
  · exact (Complex.continuous_re.comp (fourier 2).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-- Parseval applied to the first angular moment in (A.4). -/
theorem hasSum_besselJ_second_moment (r : ℝ) :
    HasSum (fun m : ℤ ↦ (m : ℝ)^2 * ‖besselJ m r‖^2) (r^2 / 2) := by
  let f : C(T, ℂ) := ⟨fun x ↦ ((r : ℂ) * (toCircle x : ℂ).re) * generator r x,
    (continuous_const.mul (Complex.continuous_ofReal.comp (Complex.continuous_re.comp
      (continuous_subtype_val.comp continuous_toCircle)))).mul (generator r).continuous⟩
  have hc := (hasSum_besselJ_generating_firstMoment r 1 one_ne_zero).summable
  have hs (x : T) := hasSum_besselJ_generating_firstMoment r (toCircle x : ℂ) (Circle.coe_ne_zero _)
  have hsum := parseval_generating (fun m : ℤ ↦ (m : ℂ) * besselJ m r) (by simpa using hc) f
    (fun x ↦ by
      have he : (r : ℂ) / 2 * ((toCircle x : ℂ) + (toCircle x : ℂ)⁻¹) =
          (r : ℂ) * (toCircle x : ℂ).re := by
        rw [Complex.inv_eq_conj (Circle.norm_coe _), Complex.add_conj]
        push_cast
        ring
      simpa only [mode_eq, mul_assoc, he, series_phase, generator, f, ContinuousMap.coe_mk] using hs x)
  have hnorm (x : T) : ‖f x‖ ^ 2 = r ^ 2 * (toCircle x : ℂ).re ^ 2 := by
    simp [f, generator, Complex.norm_exp, Real.norm_eq_abs, mul_pow]
  simp_rw [hnorm, integral_const_mul, integral_re_sq] at hsum
  convert hsum using 1
  · ext m
    simp [mul_pow]
  · ring

end CriticalPoint
