module

public import CriticalPoint.Analysis.BesselAngularIntegral
public import CriticalPoint.Analysis.BesselAmplitudeCorrection
public import CriticalPoint.Analysis.BesselQuadraticPhase
import CriticalPoint.Analysis.FresnelAsymptotic
import Mathlib.Tactic

/-! Fixed-order stationary phase for the integer-order Bessel functions, Lemma A.1. -/

public section
open Real Filter
open scoped Topology
namespace CriticalPoint

private theorem bessel_quarter_error (m : ℤ) :
    ∃ C : ℝ, ∀ (r : ℝ), 0 < r → ‖Complex.besselJ m r -
      ((2 / π * ∫ t in 0..√2, cos (r - m*π/2 - r*t^2/2) : ℝ) : ℂ)‖ ≤ C / r := by
  obtain ⟨C, hC⟩ := bessel_amplitude_correction m
  refine ⟨2 / π * C, fun r hr ↦ ?_⟩
  rw [besselJ_eq_quarter_integral_cos, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    ← bessel_quadratic_phase_substitution, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 2 / π)]
  let F (t : ℝ) := cos (r*cos t - m*π/2)
  have hsplit : (∫ t in 0..π/2, F t * cos (m*t)) - (∫ t in 0..π/2, F t * cos (t/2)) =
      ∫ t in 0..π/2, (cos (m*t)-cos (t/2)) * F t := by
    rw [← intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by dsimp [F]; fun_prop) _ _)
      (Continuous.intervalIntegrable (by dsimp [F]; fun_prop) _ _)]
    apply intervalIntegral.integral_congr
    intro t _
    ring
  rw [hsplit]
  simpa only [F, mul_div_assoc] using mul_le_mul_of_nonneg_left (hC r hr (m*π/2)) (le_of_lt
    (by positivity : 0 < 2 / π))

private theorem bessel_fixed_order_of_fresnel
    (hF : ∃ C : ℝ, ∀ r > 0,
      ‖(∫ t in 0..√2, Complex.exp (((-(r*t^2/2) : ℝ) : ℂ) * Complex.I)) -
        ((↑(√π/2) : ℂ) * (1 - Complex.I)) / (↑(√r) : ℂ)‖ ≤ C/r) (m : ℤ) :
    ∃ C : ℝ, ∀ (r : ℝ), 0 < r →
      ‖Complex.besselJ m r - ((√(2/π) / √r * cos (r-π/4-m*π/2) : ℝ) : ℂ)‖ ≤ C / r := by
  obtain ⟨CF,hCF⟩ := hF
  obtain ⟨CB,hCB⟩ := bessel_quarter_error m
  refine ⟨CB + (2/π)*CF, fun r hr ↦ ?_⟩
  let θ := r - m*π/2
  let F := ∫ t in 0..√2, Complex.exp (((-(r*t^2/2) : ℝ) : ℂ) * Complex.I)
  let a := Complex.exp ((↑θ : ℂ) * Complex.I)
  let L := (↑(√π/2) : ℂ) * (1 - Complex.I)
  have ha : ‖a‖ = 1 := by simp [a, Complex.norm_exp]
  have hmain := bessel_fresnel_normalization θ
  change (2/π) * (a*L).re = _ at hmain
  have hphase : r-π/4-m*π/2 = θ-π/4 := by dsimp [θ]; ring
  have hleading : √(2/π) / √r * cos (r-π/4-m*π/2) = (2/π)*(a*(L/(↑(√r) : ℂ))).re := by
    rw [hphase, ← mul_div_right_comm, ← hmain, ← mul_div_assoc, Complex.div_ofReal_re]
    ring
  let b := (2 / π) * (a * F).re
  have h₁ : ‖Complex.besselJ m r - (b : ℂ)‖ ≤ CB / r := by
    simpa only [b, a, F, θ, bessel_quadratic_phase_realPart] using hCB r hr
  have h₂ : ‖(b : ℂ) - ((√(2/π) / √r * cos (r-π/4-m*π/2) : ℝ) : ℂ)‖ ≤
      (2 / π) * (CF / r) := by
    rw [hleading, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    dsimp only [b]
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 2 / π), ← Complex.sub_re, ← mul_sub]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      _ ≤ ‖a*(F-L/(↑(√r) : ℂ))‖ := Complex.abs_re_le_norm _
      _ = ‖F-L/(↑(√r) : ℂ)‖ := by rw [norm_mul, ha, one_mul]
      _ ≤ _ := hCF r hr
  refine (norm_sub_le_norm_sub_add_norm_sub _ (b : ℂ) _).trans ((add_le_add h₁ h₂).trans_eq ?_)
  ring

private theorem tendsto_scaled_bessel_error (m : ℤ) {C : ℝ}
    (hC : ∀ (r : ℝ), 0 < r →
      ‖Complex.besselJ m r - ((√(2/π) / √r * cos (r-π/4-m*π/2) : ℝ) : ℂ)‖ ≤ C/r) :
    Tendsto (fun r : ℝ ↦ (↑(√r) : ℂ) * Complex.besselJ m r -
      ((√(2/π) * cos (r-π/4-m*π/2) : ℝ) : ℂ)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hlim : Tendsto (fun r : ℝ ↦ C / √r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) _ hlim
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hs := Real.sqrt_pos.mpr hr
  have heq : (↑(√r) : ℂ) * ((↑(√(2/π) / √r * cos (r-π/4-m*π/2)) : ℂ)) =
      ((√(2/π) * cos (r-π/4-m*π/2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    field_simp
  rw [← heq, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  refine (mul_le_mul_of_nonneg_left (hC r hr) hs.le).trans_eq ?_
  field_simp
  rw [Real.sq_sqrt hr.le, mul_comm]

/-- Lemma A.1, with a fixed-order error bounded by a constant times `1/r`. -/
theorem besselJ_fixed_order_asymptotic (m : ℤ) :
    ∃ C : ℝ, ∀ (r : ℝ), 0 < r →
      ‖Complex.besselJ m r - ((√(2/π) / √r * cos (r-π/4-m*π/2) : ℝ) : ℂ)‖ ≤ C / r := by
  apply bessel_fixed_order_of_fresnel _ m
  refine ⟨(π/2 + 2) / √2, fun r hr ↦ ?_⟩
  have h := scaled_fresnel_error (a := √2) (by positivity) hr
  have hphase : Complex.exp (-Complex.I * (π/4 : ℝ)) =
      ((↑(√2/2) : ℂ) * (1 - Complex.I)) := by
    rw [show -Complex.I * (↑(π/4 : ℝ) : ℂ) = ((↑(-(π/4)) : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_four, Real.sin_pi_div_four, Complex.ofReal_neg]
    ring
  have hcoef : √(π/2) * (√2/2) = √π/2 := by
    rw [sqrt_div pi_pos.le]
    field_simp
  rw [hphase, ← mul_assoc, ← Complex.ofReal_mul, hcoef] at h
  convert h using 4
  funext t
  congr 1
  push_cast
  ring

/-- The scaled fixed-order asymptotic used in Proposition 7.11. -/
theorem tendsto_besselJ_fixed_order (m : ℤ) :
    Tendsto (fun r : ℝ ↦ (↑(√r) : ℂ) * Complex.besselJ m r -
      ((√(2/π) * cos (r-π/4-m*π/2) : ℝ) : ℂ)) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := besselJ_fixed_order_asymptotic m
  exact tendsto_scaled_bessel_error m hC

end CriticalPoint
