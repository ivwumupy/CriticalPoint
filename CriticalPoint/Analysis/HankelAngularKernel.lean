module

public import CriticalPoint.Analysis.BesselGeneratingSeries
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! Angular Fourier integral of the Euclidean Fourier kernel in polar coordinates. -/

public noncomputable section
open MeasureTheory Set Complex Real

namespace CriticalPoint

private def cis (t : ℝ) : ℂ := Complex.exp (t * I)

private theorem cis_mul (s t : ℝ) : cis (s+t) = cis s * cis t := by
  simp [cis, add_mul, Complex.exp_add]

private theorem cis_zpow (t : ℝ) (m : ℤ) : cis t ^ m = cis (m*t) := by
  simp only [cis, Complex.ofReal_mul, Complex.ofReal_intCast, ← Complex.exp_int_mul, mul_assoc]

private theorem norm_cis (t : ℝ) : ‖cis t‖ = 1 := by simp [cis, Complex.norm_exp]

private theorem integral_cis (n : ℤ) :
    (∫ t in Ioo (-π) π, cis (n*t)) = if n = 0 then (2 * π : ℂ) else 0 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (neg_le_self pi_pos.le)]
  by_cases hn : n = 0
  · simp [hn, cis, sub_neg_eq_add, two_mul]
  · simp only [ite_eq_right hn]
    have heq (x : ℝ) : cis (n*x) = Complex.exp ((n*I) * x) := by
      dsimp [cis]; push_cast; congr 1; ring
    simp_rw [heq]
    rw [integral_exp_mul_complex (mul_ne_zero (by exact_mod_cast hn) I_ne_zero)]
    have hper := Complex.exp_int_mul_two_pi_mul_I n
    have h : (n : ℂ) * I * π = n * I * (-(π : ℂ)) + n * (2*π*I) := by ring
    push_cast
    rw [h, Complex.exp_add, hper, mul_one, sub_self, zero_div]

/-- The angular factor of the Fourier transform of a polar mode of integer order. -/
theorem integral_hankel_angular_kernel (k : ℤ) (a θ : ℝ) :
    (∫ t in Ioo (-π) π, Complex.exp (-I * a * (Real.cos (t-θ) : ℝ)) *
        Complex.exp (I * (k : ℂ) * t)) =
      (2 * π : ℂ) * (-I)^k * Complex.exp (I * (k : ℂ) * θ) * besselJ k a := by
  let A (m : ℤ) := besselJ m a * (-I)^m * cis (m*θ)
  let F (m : ℤ) (t : ℝ) := A m * cis ((k-m)*t)
  have hnorm (m : ℤ) (t : ℝ) : ‖F m t‖ = ‖besselJ m a‖ := by
    simp [F,A,norm_cis,norm_zpow]
  have hsum (t : ℝ) : HasSum (fun m : ℤ ↦ F m t)
      (Complex.exp (-I * a * (Real.cos (t-θ) : ℝ)) * Complex.exp (I*k*t)) := by
    let q := cis (θ-t)
    have hq : q ≠ 0 := Complex.exp_ne_zero _
    have hgen := (hasSum_besselJ_generating (a : ℂ) (-I*q)
      (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hq)).mul_right (cis (k*t))
    have hinv : (-I*q)⁻¹ = I * q⁻¹ := by simp [mul_inv_rev, Complex.inv_I, mul_comm]
    have hcos : q + q⁻¹ = 2 * (Real.cos (t-θ) : ℝ) := by
      rw [← Real.cos_neg (t-θ), neg_sub, Complex.ofReal_cos, Complex.two_cos]
      dsimp [q,cis]
      rw [← Complex.exp_neg, neg_mul]
    have heq : (a : ℂ)/2*((-I*q)-(-I*q)⁻¹) = -I*a*(Real.cos (t-θ) : ℝ) := by
      rw [hinv]
      linear_combination (-I*a/2) * hcos
    have hk : cis ((k : ℝ)*t) = Complex.exp (I*k*t) := by dsimp [cis]; push_cast; congr 1; ring
    rw [heq, hk] at hgen
    apply hgen.congr_fun
    intro m
    dsimp only [F,A,q]
    rw [← hk, mul_zpow, cis_zpow]
    rw [← mul_assoc, mul_assoc _ (cis _), ← cis_mul, mul_assoc _ (cis _), ← cis_mul]
    congr 2
    ring
  have hi (m : ℤ) : IntegrableOn (F m) (Ioo (-π) π) := by
    have hc : Continuous (F m) := by dsimp [F,cis]; fun_prop
    exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hsu : Summable fun m : ℤ ↦ ∫ t in Ioo (-π) π, ‖F m t‖ := by
    simp_rw [hnorm, setIntegral_const, smul_eq_mul]
    have H := (hasSum_besselJ_generating (a : ℂ) 1 one_ne_zero).summable.norm
    simp only [one_zpow, mul_one] at H
    exact H.mul_left _
  have hx (m : ℤ) : (∫ t in Ioo (-π) π, F m t) =
      if m = k then A m * (2 * π : ℂ) else 0 := by
    dsimp only [F]
    simp_rw [← Int.cast_sub k m]
    rw [integral_const_mul, integral_cis]
    by_cases h : m = k
    · simp [h]
    · simp [h, Ne.symm h, sub_eq_zero]
  calc
    _ = ∫ t in Ioo (-π) π, ∑' m : ℤ, F m t := integral_congr_ae
      (Filter.Eventually.of_forall fun t ↦ (hsum t).tsum_eq.symm)
    _ = ∑' m : ℤ, ∫ t in Ioo (-π) π, F m t := (integral_tsum_of_summable_integral_norm hi hsu).symm
    _ = _ := by
      simp_rw [hx]
      rw [tsum_ite_eq]
      dsimp [A,cis]
      push_cast
      rw [show (k:ℂ) * θ * I = I*k*θ by ring]
      ring

end CriticalPoint
