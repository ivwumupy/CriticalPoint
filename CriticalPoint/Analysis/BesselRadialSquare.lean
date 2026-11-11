module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-! Radial square integrals in Corollaries A.3 and A.4 of Gu–Yau. -/

public section
open Set MeasureTheory
namespace CriticalPoint

/-- Integrating the adjacent-order derivative identity compares the radial integrals
two orders apart. -/
theorem radial_square_order_step {f g h : ℝ → ℝ} (k R : ℝ) (hR : 0 ≤ R)
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) (hg0 : g 0 = 0)
    (hd : ∀ x > 0, HasDerivAt g ((f x - h x) / 2) x)
    (hrec : ∀ x > 0, x * (f x + h x) = 2 * k * g x) :
    (∫ x in 0..R, x * h x ^ 2) = (∫ x in 0..R, x * f x ^ 2) - 2 * k * g R ^ 2 := by
  have h₁ := (continuous_id.mul (hf.pow 2)).intervalIntegrable (μ := volume) 0 R
  have h₂ := (continuous_id.mul (hh.pow 2)).intervalIntegrable (μ := volume) 0 R
  have hprim : (∫ x in 0..R, (x * f x ^ 2 - x * h x ^ 2)) =
      2*k*g R^2 - 2*k*g 0^2 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR
      ((continuous_const.mul (hg.pow 2)).continuousOn) _ (h₁.sub h₂)
    intro x hx
    convert ((hd x hx.1).pow 2).const_mul (2*k) using 1
    dsimp
    linear_combination (f x - h x) * hrec x hx.1
  rw [intervalIntegral.integral_sub (f := fun x ↦ x * f x ^ 2)
    (g := fun x ↦ x * h x ^ 2) h₁ h₂, hg0] at hprim
  linarith

/-- The boundary expression for the radial square integral, written using the
next-order mode in place of the derivative. -/
theorem radial_square_boundary_identity {f g : ℝ → ℝ} (k R : ℝ) (hR : 0 ≤ R)
    (hf : Continuous f) (hg : Continuous g)
    (hdf : ∀ x > 0, HasDerivAt f (k / x * f x - g x) x)
    (hdg : ∀ x > 0, HasDerivAt g (f x - (k+1) / x * g x) x) :
    2 * (∫ x in 0..R, x * f x ^ 2) =
      R^2 * (f R ^ 2 + g R ^ 2) - 2*k*R*f R*g R := by
  let F (x : ℝ) := x^2 * (f x ^ 2 + g x ^ 2) - 2*k*x*f x*g x
  have hF : Continuous F := by dsimp [F]; fun_prop
  have h₁ := (continuous_id.mul (hf.pow 2)).intervalIntegrable (μ := volume) 0 R
  have hd (x : ℝ) (hx : x ∈ Ioo 0 R) : HasDerivAt F (2 * (x * f x ^ 2)) x := by
    have hf' := hdf x hx.1
    have hg' := hdg x hx.1
    have hx' := hasDerivAt_id x
    convert ((hx'.pow 2).mul ((hf'.pow 2).add (hg'.pow 2))).sub
      ((((hx'.const_mul (2*k)).mul hf').mul hg')) using 1
    · rfl
    · dsimp
      field_simp [hx.1.ne']
      ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR hF.continuousOn hd
    (h₁.const_mul 2)
  rw [intervalIntegral.integral_const_mul] at h
  simpa [F] using h

/-- Where the radius is at least twice the order, a linear bound for the radial
integral bounds the mode uniformly at scale `√R`. -/
theorem sqrt_mul_abs_le_of_radial_square {f g : ℝ → ℝ} {k R C : ℝ} (hR : 0 < R)
    (hC : 0 ≤ C) (hk : 2 * |k| ≤ R)
    (hI : (∫ x in 0..R, x * f x ^ 2) ≤ C * R)
    (hid : 2 * (∫ x in 0..R, x * f x ^ 2) =
      R ^ 2 * (f R ^ 2 + g R ^ 2) - 2*k*R*f R*g R) :
    √R * |f R| ≤ √(8 * C / 3) := by
  have hk₂ : 4*k^2 ≤ R^2 := by
    convert pow_le_pow_left₀ (by positivity : 0 ≤ 2*|k|) hk 2 using 1
    rw [mul_pow, sq_abs]
    ring
  have hmain : 3 * R^2 * f R^2 ≤ 8 * C * R := by
    nlinarith only [hid,hI,sq_nonneg (R*g R-k*f R),
      mul_le_mul_of_nonneg_right hk₂ (sq_nonneg (f R))]
  have hsmall : R * f R ^ 2 ≤ 8*C/3 := by
    apply le_of_mul_le_mul_left (a := R) _ hR
    nlinarith only [hmain]
  apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
  simpa only [mul_pow, Real.sq_sqrt hR.le, sq_abs, Real.sq_sqrt (by positivity : 0 ≤ 8*C/3)] using hsmall

end CriticalPoint
