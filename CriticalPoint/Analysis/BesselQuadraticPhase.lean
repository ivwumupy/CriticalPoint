module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

/-! The change to a quadratic phase in Lemma A.1 of Gu–Yau. -/

public section
open Real intervalIntegral MeasureTheory

namespace CriticalPoint

/-- The half-angle factor is the Jacobian of the coordinate which straightens
the oscillatory phase exactly on the half quadrant. -/
theorem bessel_quadratic_phase_substitution (r phase : ℝ) :
    (∫ t in 0..π/2, cos (r * cos t - phase) * cos (t/2)) =
      ∫ s in 0..√2, cos (r - phase - r * s ^ 2 / 2) := by
  let f := fun t : ℝ ↦ 2 * sin (t/2)
  let g := fun s : ℝ ↦ cos (r - phase - r * s ^ 2 / 2)
  have hd (t : ℝ) : HasDerivAt f (cos (t/2)) t := by
    convert ((((hasDerivAt_id t).div_const 2).sin).const_mul 2) using 1 <;> simp [f]
    ring
  have h := integral_comp_mul_deriv (g := g) (a := 0) (b := π/2) (fun t _ ↦ hd t)
    (by fun_prop) (by dsimp [g]; fun_prop)
  have hcos (t : ℝ) : cos t = 1 - 2 * sin (t/2) ^ 2 := by
    have h₂ := cos_two_mul (t/2)
    rw [show 2*(t/2) = t by ring] at h₂
    nlinarith [sin_sq_add_cos_sq (t/2)]
  have he (t : ℝ) : g (f t) = cos (r * cos t - phase) := by
    dsimp only [f,g]
    rw [hcos t]
    congr 1
    ring
  simp only [Function.comp_apply, he] at h
  have h₀ : f 0 = 0 := by simp [f]
  have hπ : f (π/2) = √2 := by
    simp only [f, show π / 2 / 2 = π / 4 by ring, sin_pi_div_four]
    ring
  simpa only [h₀,hπ] using h

/-- The cosine integral after the quadratic substitution is a rotated Fresnel integral. -/
theorem bessel_quadratic_phase_realPart (R r θ : ℝ) :
    (∫ t in 0..R, cos (θ - r * t ^ 2 / 2)) =
      (Complex.exp ((θ : ℂ) * Complex.I) *
        ∫ t in 0..R, Complex.exp (((-(r * t ^ 2 / 2) : ℝ) : ℂ) * Complex.I)).re := by
  let f (t : ℝ) := Complex.exp (((-(r * t ^ 2 / 2) : ℝ) : ℂ) * Complex.I)
  let a := Complex.exp ((θ : ℂ) * Complex.I)
  have hf : Continuous (fun t ↦ a * f t) := by dsimp [a, f]; fun_prop
  change _ = (a * ∫ t in 0..R, f t).re
  rw [← intervalIntegral.integral_const_mul]
  change _ = RCLike.re (∫ t in 0..R, a * f t)
  rw [← intervalIntegral_re (hf.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only [a, f]
  change _ = (Complex.exp _ * Complex.exp _).re
  rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, Complex.exp_ofReal_mul_I_re]
  rfl

/-- The coefficient produced by the Fresnel integral matches the Bessel normalization. -/
theorem bessel_fresnel_normalization (θ : ℝ) :
    (2 / π) * (Complex.exp ((θ : ℂ) * Complex.I) *
      ((↑(√π / 2) : ℂ) * (1 - Complex.I))).re =
        √(2 / π) * cos (θ - π/4) := by
  rw [cos_sub, sin_pi_div_four, cos_pi_div_four, sqrt_div (by norm_num)]
  rw [Complex.exp_mul_I]
  simp [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.mul_re, Complex.mul_im]
  have hp : 0 < √π := sqrt_pos.mpr pi_pos
  field_simp
  ring_nf
  rw [sq_sqrt pi_pos.le, sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

end CriticalPoint
