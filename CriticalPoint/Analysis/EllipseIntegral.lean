module

public import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The reciprocal ellipse quadratic integral

For arbitrary nonzero real `a,b`, the angular integral of
`((a*cos θ)^2 + (b*sin θ)^2)⁻¹` over `0..2π` is `2π / |a*b|`.
This is the exact angular factor in the Morse critical-point flux computation
of Gu–Yau, Proposition 2.2 (`critical-points.pdf`, pp. 3–4; extraction lines
143–169). The nonlinear small-circle limit and weighted divergence identity
are separate results.

The proof first treats positive coefficients. Their quadratic denominator is
strictly positive on the unit circle. The rational function
`F(z) = ((a+b) - (a-b)z²) / ((a+b) + (a-b)z²)` has no pole on the closed unit
disk because `|a-b| < a+b`. Its real part on the boundary equals `a*b` times
the reciprocal ellipse quadratic. The complex mean-value theorem, followed
by the real continuous linear map, evaluates its genuine circle average.
Continuity supplies circle integrability. Finally, replacing the coefficients
by their absolute values handles every possible sign without changing the
integrand. No integrability/evaluation premise or singular substitution is used.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

open Complex MeasureTheory Metric Real Set

namespace CriticalPoint

private theorem ellipse_quadratic_pos (a b x y : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hunit : x ^ 2 + y ^ 2 = 1) : 0 < (a * x) ^ 2 + (b * y) ^ 2 := by
  by_cases hx : x = 0
  · have hy : y ≠ 0 := by
      intro hy
      norm_num [hx, hy] at hunit
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (mul_ne_zero hb hy))
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (mul_ne_zero ha hx)) (sq_nonneg _)

private theorem ellipse_denominator_ne_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (↑(a + b) : ℂ) + (↑(a - b) : ℂ) * z ^ 2 ≠ 0 := by
  have hab : |a - b| < a + b := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  have hnorm : ‖(↑(a - b) : ℂ) * z ^ 2‖ < ‖(↑(a + b) : ℂ)‖ := by
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow,
      abs_of_pos (add_pos ha hb)]
    calc
      |a - b| * ‖z‖ ^ 2 ≤ |a - b| * 1 := by
        gcongr
        nlinarith [norm_nonneg z]
      _ < a + b := by simpa using hab
  intro hzero
  have heq : (↑(a - b) : ℂ) * z ^ 2 = -(↑(a + b) : ℂ) := by
    linear_combination hzero
  rw [heq, norm_neg] at hnorm
  exact (lt_irrefl _) hnorm

private theorem ellipse_kernel_re (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (z : ℂ) (hz : ‖z‖ = 1) :
    (((↑(a + b) : ℂ) - (↑(a - b) : ℂ) * z ^ 2) /
      ((↑(a + b) : ℂ) + (↑(a - b) : ℂ) * z ^ 2)).re =
      a * b / ((a * z.re) ^ 2 + (b * z.im) ^ 2) := by
  have hsq : z.re ^ 2 + z.im ^ 2 = 1 := by
    simpa [Complex.normSq_apply, pow_two, hz] using Complex.normSq_eq_norm_sq z
  have hp : (z ^ 2).re ^ 2 + (z ^ 2).im ^ 2 = 1 := by
    calc
      _ = Complex.normSq (z ^ 2) := by rw [Complex.normSq_apply]; ring
      _ = ‖z ^ 2‖ ^ 2 := Complex.normSq_eq_norm_sq _
      _ = 1 := by rw [norm_pow, hz, one_pow, one_pow]
  rw [Complex.div_re, ← add_div]
  have hnum : (((↑(a + b) : ℂ) - (↑(a - b) : ℂ) * z ^ 2).re *
        ((↑(a + b) : ℂ) + (↑(a - b) : ℂ) * z ^ 2).re +
      ((↑(a + b) : ℂ) - (↑(a - b) : ℂ) * z ^ 2).im *
        ((↑(a + b) : ℂ) + (↑(a - b) : ℂ) * z ^ 2).im) = 4 * (a * b) := by
    simp only [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, zero_add, add_zero, sub_zero, zero_sub]
    calc
      _ = (a + b) ^ 2 - (a - b) ^ 2 *
          ((z ^ 2).re ^ 2 + (z ^ 2).im ^ 2) := by ring
      _ = 4 * (a * b) := by rw [hp]; ring
  have hden : Complex.normSq ((↑(a + b) : ℂ) + (↑(a - b) : ℂ) * z ^ 2) =
      4 * ((a * z.re) ^ 2 + (b * z.im) ^ 2) := by
    rw [Complex.normSq_add]
    simp only [Complex.normSq_mul, map_pow, Complex.normSq_ofReal,
      Complex.normSq_eq_norm_sq z, hz, one_pow, mul_one]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im, zero_mul, sub_zero]
    simp only [pow_two, Complex.mul_re]
    nlinarith [hsq]
  rw [hnum, hden]
  have hd := (ellipse_quadratic_pos a b z.re z.im ha hb hsq).ne'
  apply (div_eq_div_iff (mul_ne_zero (by norm_num) hd) hd).mpr
  ring

private theorem integral_inv_ellipse_quadratic_pos (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      ((a * Real.cos θ) ^ 2 + (b * Real.sin θ) ^ 2)⁻¹) =
      2 * Real.pi / (a * b) := by
  let F : ℂ → ℂ := fun z ↦
    ((↑(a + b) : ℂ) - (↑(a - b) : ℂ) * z ^ 2) /
      ((↑(a + b) : ℂ) + (↑(a - b) : ℂ) * z ^ 2)
  have hF : DiffContOnCl ℂ F (ball 0 |(1 : ℝ)|) := by
    apply DifferentiableOn.diffContOnCl
    rw [abs_one, closure_ball _ one_ne_zero]
    apply DifferentiableOn.div (by fun_prop) (by fun_prop)
    intro z hz
    exact ellipse_denominator_ne_zero ha hb (by simpa using hz)
  have hFc : CircleIntegrable F 0 1 :=
    (hF.continuousOn_ball.mono sphere_subset_closedBall).circleIntegrable'
  have havg : Real.circleAverage (Complex.reCLM ∘ F) 0 1 = 1 := by
    rw [Complex.reCLM.circleAverage_comp_comm hFc, hF.circleAverage]
    change (F 0).re = 1
    simp only [F, zero_pow two_ne_zero, mul_zero, sub_zero, add_zero]
    rw [div_self (Complex.ofReal_ne_zero.mpr (add_pos ha hb).ne')]
    rfl
  have hpoint (θ : ℝ) : (Complex.reCLM ∘ F) (circleMap 0 1 θ) =
      (a * b) * ((a * Real.cos θ) ^ 2 + (b * Real.sin θ) ^ 2)⁻¹ := by
    change (F (circleMap 0 1 θ)).re = _
    dsimp only [F]
    rw [ellipse_kernel_re a b ha.ne' hb.ne' _ (by simp),
      circleMap_zero_re, circleMap_zero_im]
    simp only [one_mul, div_eq_mul_inv]
  rw [Real.circleAverage_def] at havg
  simp_rw [hpoint] at havg
  rw [intervalIntegral.integral_const_mul, smul_eq_mul] at havg
  apply (eq_div_iff (mul_ne_zero ha.ne' hb.ne')).mpr
  have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have h := congrArg (fun x : ℝ ↦ (2 * Real.pi) * x) havg
  rw [← mul_assoc, mul_inv_cancel₀ hpi, one_mul, mul_one] at h
  simpa only [mul_comm] using h

/-- The reciprocal quadratic ellipse integral for either sign of each axis. -/
theorem integral_inv_ellipse_quadratic (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      ((a * Real.cos θ) ^ 2 + (b * Real.sin θ) ^ 2)⁻¹) =
      2 * Real.pi / |a * b| := by
  simpa only [mul_pow, sq_abs, ← abs_mul] using
    integral_inv_ellipse_quadratic_pos |a| |b| (abs_pos.mpr ha) (abs_pos.mpr hb)


end CriticalPoint
