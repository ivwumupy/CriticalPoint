module

public import CriticalPoint.Analysis.BesselTurningPointBound
import Mathlib.Tactic

/-! Decay of the integer Bessel modes below half their order (Lemma A.9). -/

public section
open Complex Real

namespace CriticalPoint

private theorem intBessel_norm (k : ℤ) (x : ℝ) :
    ‖besselJ k x‖ = |(besselJ k x).re| := by
  rw [besselJ_eq_integral_cos, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs]

/-- Each use of the adjacent-order recurrence gains a factor of two thirds
when the order stays above three quarters of the initial order. -/
private theorem bessel_window_bound {x n : ℝ} (hx : 0 ≤ x) (hn : 0 < n)
    (hx' : x ≤ n / 2) (d : ℕ) (k : ℤ) (hk : 3 * n / 4 + d ≤ |(k : ℝ)|) :
    ‖besselJ k x‖ ≤ (2 / 3 : ℝ)^d := by
  induction d generalizing k with
  | zero => simpa only [pow_zero] using norm_besselJ_int_le_one k x
  | succ d ih =>
    have hkm : |(k : ℝ)| ≤ |(k : ℝ)-1| + 1 := by
      simpa using abs_add_le ((k:ℝ)-1) 1
    have hkp : |(k : ℝ)| ≤ |(k : ℝ)+1| + 1 := by
      simpa using abs_sub ((k:ℝ)+1) 1
    rw [Nat.cast_succ] at hk
    have hm := ih (k-1) (by push_cast; linarith)
    have hp := ih (k+1) (by push_cast; linarith)
    have hkpos : 0 < |(k : ℝ)| := by linarith [Nat.cast_nonneg (α := ℝ) d]
    have hratio : x ≤ (2/3 : ℝ) * |(k : ℝ)| := by
      linarith [Nat.cast_nonneg (α := ℝ) d]
    let B := (2/3 : ℝ)^d
    rw [intBessel_norm] at hm hp ⊢
    have hsum : |(besselJ (k-1 : ℤ) x).re + (besselJ (k+1 : ℤ) x).re| ≤ B+B :=
      (abs_add_le ..).trans (add_le_add hm hp)
    have heq := congrArg abs (besselJ_re_adjacent_sum k x)
    simp only [abs_mul, abs_of_nonneg hx, abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))] at heq
    rw [pow_succ]
    apply le_of_mul_le_mul_left (a := 2 * |(k:ℝ)|) _ (by positivity)
    have hB : 0 ≤ B+B := by dsimp [B]; positivity
    calc
      _ = x * |(besselJ (k-1 : ℤ) x).re + (besselJ (k+1 : ℤ) x).re| := heq.symm
      _ ≤ x * (B+B) := mul_le_mul_of_nonneg_left hsum hx
      _ ≤ (2/3 * |(k:ℝ)|) * (B+B) := mul_le_mul_of_nonneg_right hratio hB
      _ = _ := by dsimp [B]; ring

private theorem window_polynomial_bound (d : ℕ) :
    (2/3 : ℝ)^d * ((d:ℝ)+5)^2 ≤ 25 := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    rw [pow_succ, Nat.cast_succ]
    have h : (2/3 : ℝ) * ((d:ℝ)+1+5)^2 ≤ ((d:ℝ)+5)^2 := by
      nlinarith [sq_nonneg (d:ℝ), Nat.cast_nonneg (α := ℝ) d]
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2/3 : ℝ)^d)).trans ih

/-- The estimate in Appendix A.9 with an explicit universal constant. -/
theorem besselJ_nonstationary_bound (k : ℤ) (hk : k ≠ 0) (x : ℝ)
    (hx : 0 ≤ x) (horder : x ≤ |(k:ℝ)| / 2) :
    ‖besselJ k x‖ ≤ 400 / (k:ℝ)^2 := by
  let d := k.natAbs / 4
  have h₀ : (k.natAbs : ℝ) = |(k:ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have h₁ : 4 * d ≤ k.natAbs := by dsimp [d]; omega
  have h₂ : k.natAbs < 4 * (d+1) := by dsimp [d]; omega
  have h₁' : 4 * (d:ℝ) ≤ |(k:ℝ)| := by rw [← h₀]; exact_mod_cast h₁
  have h₂' : |(k:ℝ)| < 4 * ((d:ℝ)+1) := by rw [← h₀]; exact_mod_cast h₂
  have hkpos : 0 < |(k:ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk)
  have hb := bessel_window_bound hx hkpos horder d k (by linarith)
  have hsq : (k:ℝ)^2 ≤ (4*((d:ℝ)+5))^2 := by
    rw [← sq_abs]
    exact sq_le_sq' (by linarith [abs_nonneg (k:ℝ), Nat.cast_nonneg (α := ℝ) d]) (by linarith)
  apply (le_div_iff₀ (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hk))).mpr
  calc _ ≤ (2/3 : ℝ)^d * (4*((d:ℝ)+5))^2 :=
           mul_le_mul hb hsq (sq_nonneg _) (by positivity)
       _ = 16 * ((2/3 : ℝ)^d * ((d:ℝ)+5)^2) := by ring
       _ ≤ 400 := by linarith [window_polynomial_bound d]

end CriticalPoint
