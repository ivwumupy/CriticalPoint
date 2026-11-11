module

public import CriticalPoint.Analysis.BesselAngularTail
public import Mathlib.Analysis.Complex.Circle
import Mathlib.Tactic

/-! Uniform leading term for the finite angular expansions in Proposition 7.11. -/

public section
open Complex Filter
open scoped Topology ComplexConjugate
namespace CriticalPoint

private theorem exp_sub_mode (t : ℝ) (m : ℤ) :
    exp ((↑(t - m * Real.pi / 2) : ℂ) * I) = exp (t * I) * (-I) ^ m := by
  have h : exp (-(Real.pi / 2 * I)) = -I := by
    rw [exp_neg, exp_pi_div_two_mul_I]
    apply inv_eq_of_mul_eq_one_right
    simp
  rw [← h, ← exp_int_mul, ← exp_add]
  congr 1
  push_cast
  ring

/-- Pair opposite indices to identify the oscillatory cosine sum with a single
real part. The cutoff may be any finite symmetric set of modes. -/
theorem finite_bessel_cosine_sum (F : Finset ℤ) (hF : ∀ m ∈ F, -m ∈ F)
    (c : ℤ → ℂ) (hc : ∀ m, c (-m) = (-1 : ℂ) ^ m * star (c m))
    (t : ℝ) (z : Circle) :
    (∑ m ∈ F, c m * (z : ℂ)^m * (Real.cos (t - m*Real.pi/2) : ℂ)) =
      ((exp (t*I) * ∑ m ∈ F, (-I)^m * c m * (z : ℂ)^m).re : ℂ) := by
  let P (m : ℤ) := exp (t*I) * (-I)^m * c m * (z : ℂ)^m
  have hneg (m : ℤ) : conj (c (-m) * (z : ℂ)^(-m)) =
      (-1 : ℂ)^m * (c m * (z : ℂ)^m) := by
    simp only [hc, map_mul, map_zpow₀, map_neg, map_one, starRingEnd_apply, star_star]
    rw [show star (z : ℂ) = (z : ℂ)⁻¹ from (Complex.inv_eq_conj z.norm_coe).symm]
    simp [mul_assoc]
  have hmode (m : ℤ) :
      2 * (c m * (z : ℂ)^m * (Real.cos (t - m*Real.pi/2) : ℂ)) =
      P m + conj (P (-m)) := by
    let θ := t - m * Real.pi / 2
    have he : exp ((θ : ℂ)*I) + conj (exp ((θ : ℂ)*I)) =
        2 * (Real.cos θ : ℂ) := by rw [add_conj, exp_ofReal_mul_I_re]; push_cast; rfl
    have hphase : conj ((-I)^(-m)) * (-1 : ℂ)^m = conj ((-I)^m) := by
      simp only [map_zpow₀, map_neg, conj_I, neg_neg]
      rw [zpow_neg, ← inv_zpow, ← mul_zpow]
      congr 1
      rw [show I⁻¹ = -I by apply inv_eq_of_mul_eq_one_right; simp]
      ring
    change 2 * (c m * (z : ℂ)^m * (Real.cos θ : ℂ)) = _
    rw [show (2 : ℂ) * (c m * (z : ℂ)^m * (Real.cos θ : ℂ)) =
      c m * (z : ℂ)^m * (2 * (Real.cos θ : ℂ)) by ring, ← he, exp_sub_mode]
    dsimp only [P]
    rw [show exp (t*I) * (-I)^(-m) * c (-m) * (z : ℂ)^(-m) =
      exp (t*I) * (-I)^(-m) * (c (-m) * (z : ℂ)^(-m)) by ring,
      map_mul _ (exp (t*I) * (-I)^(-m)) _, hneg, map_mul, map_mul]
    linear_combination -conj (exp (t*I)) * c m * (z : ℂ)^m * hphase
  have hperm : (∑ m ∈ F, conj (P (-m))) = ∑ m ∈ F, conj (P m) :=
    Finset.sum_bij' (fun m _ ↦ -m) (fun m _ ↦ -m) hF hF
      (fun _ _ ↦ neg_neg _) (fun _ _ ↦ neg_neg _) (fun _ _ ↦ rfl)
  have hs := Finset.sum_congr (s₁ := F) rfl (fun (m : ℤ) _ ↦ hmode m)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, hperm, ← map_sum, add_conj] at hs
  have hP : ∑ m ∈ F, P m = exp (t*I) * ∑ m ∈ F, (-I)^m * c m * (z : ℂ)^m := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ ↦ by dsimp [P]; ring)
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
    (by simpa only [hP, Complex.ofReal_mul, Complex.ofReal_ofNat] using hs)

/-- The fixed-order Bessel asymptotics give the uniform angular expansion on
every finite symmetric cutoff. -/
theorem finite_bessel_uniform_asymptotic (F : Finset ℤ) (hF : ∀ m ∈ F, -m ∈ F)
    (c : ℤ → ℂ) (hc : ∀ m, c (-m) = (-1 : ℂ) ^ m * star (c m))
    (hJ : ∀ m ∈ F, Tendsto (fun r : ℝ ↦ (↑(√r) : ℂ) * besselJ m r -
      ((√(2 / Real.pi) * Real.cos (r - Real.pi/4 - m*Real.pi/2) : ℝ) : ℂ))
      atTop (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ r : ℝ in atTop, ∀ z : Circle,
      ‖(↑(√r) : ℂ) * ∑ m ∈ F, c m * besselJ m r * (z : ℂ)^m -
        ((√(2 / Real.pi) * (exp ((↑(r - Real.pi/4) : ℂ)*I) *
          ∑ m ∈ F, (-I)^m * c m * (z : ℂ)^m).re : ℝ) : ℂ)‖ < ε := by
  let b := √(2 / Real.pi)
  let err (m : ℤ) (r : ℝ) : ℂ := (√r : ℝ) * besselJ m r -
    ((b * Real.cos (r - Real.pi/4 - m * Real.pi/2) : ℝ) : ℂ)
  have hlim : Tendsto (fun r ↦ ∑ m ∈ F, ‖c m‖ * ‖err m r‖) atTop (𝓝 0) := by
    simpa only [mul_zero, Finset.sum_const_zero] using tendsto_finsetSum F
      (fun m hm ↦ (show Tendsto (fun r : ℝ ↦ ‖c m‖ * ‖err m r‖) atTop (𝓝 (‖c m‖ * 0)) by
        exact tendsto_const_nhds.mul (tendsto_zero_iff_norm_tendsto_zero.mp (hJ m hm))))
  intro ε hε
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with r hr z
  rw [Complex.ofReal_mul, ← finite_bessel_cosine_sum F hF c hc (r-Real.pi/4) z,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le ..).trans_lt ((Finset.sum_le_sum fun m _ ↦ ?_).trans_lt hr)
  have he : (↑(√r) : ℂ) * (c m * besselJ m r * (z : ℂ)^m) -
      (b : ℂ) * (c m * (z : ℂ)^m * (Real.cos (r-Real.pi/4-m*Real.pi/2) : ℂ)) =
      c m * (z : ℂ)^m * err m r := by
    dsimp only [err]
    push_cast
    ring
  rw [he]
  simp

end CriticalPoint
