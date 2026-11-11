module

public import CriticalPoint.Analysis.BesselRadialRecurrence
public import CriticalPoint.Analysis.BesselRadialSquare
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-! Uniform radial estimates for the integer Bessel modes (Corollaries A.3 and A.4). -/

public section
open Set Complex MeasureTheory
namespace CriticalPoint

private noncomputable def J (m : ℤ) (r : ℝ) := (besselJ m r).re

private theorem contJ (m : ℤ) : Continuous (J m) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_besselJ_re_adjacent m x).continuousAt

private theorem J_deriv_pair (m : ℤ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (J m) (m / x * J m x - J (m+1) x) x ∧
    HasDerivAt (J (m+1)) (J m x - ((m : ℝ)+1) / x * J (m+1) x) x := by
  have left (k : ℤ) := besselJ_re_adjacent_sum k x
  change ∀ k : ℤ, x * (J (k-1) x + J (k+1) x) = 2 * k * J k x at left
  constructor
  · convert hasDerivAt_besselJ_re_adjacent m x using 1
    · rfl
    change (m : ℝ) / x * J m x - J (m+1) x = (J (m-1) x - J (m+1) x) / 2
    field_simp
    linarith [left m]
  · convert hasDerivAt_besselJ_re_adjacent (m+1) x using 1
    · rfl
    change J m x - ((m : ℝ)+1) / x * J (m+1) x =
      (J (m+1-1) x - J (m+1+1) x) / 2
    have h := left (m+1)
    simp only [add_sub_cancel_right, Int.cast_add, Int.cast_one] at h ⊢
    field_simp
    linarith

/-- A decreasing quadratic expression for the first two modes supplies the seed
estimate in the two-step integral recurrence. -/
private theorem seed_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ≥ 0, x * (J 0 x ^ 2 + J 1 x ^ 2) ≤ C := by
  let f := J 0
  let g := J 1
  let F (x : ℝ) := x*(f x^2+g x^2) - f x*g x + f x^2/(2*x)
  have hanti : AntitoneOn F (Ici 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x ↦ -(f x)^2/(2*x^2)) (convex_Ici _)
    · apply ContinuousOn.add
      · exact ((continuous_id.mul ((contJ 0).pow 2 |>.add ((contJ 1).pow 2))).sub
          ((contJ 0).mul (contJ 1))).continuousOn
      · apply ((contJ 0).pow 2).continuousOn.div (continuous_const.mul continuous_id).continuousOn
        intro x hx
        exact mul_ne_zero (by norm_num) (show x ≠ 0 by linarith [show (1:ℝ) ≤ x from hx])
    · intro x hx
      have hxpos : 0 < x := lt_trans zero_lt_one (by simpa [interior_Ici] using hx)
      obtain ⟨hf',hg'⟩ := J_deriv_pair 0 hxpos
      change HasDerivAt f _ x at hf'
      change HasDerivAt g _ x at hg'
      simp only [Int.cast_zero, zero_div, zero_mul, zero_sub, zero_add] at hf' hg'
      exact (show HasDerivAt F (-(f x)^2/(2*x^2)) x by
        convert (((hasDerivAt_id x).mul ((hf'.pow 2).add (hg'.pow 2))).sub (hf'.mul hg')).add
          ((hf'.pow 2).div ((hasDerivAt_id x).const_mul 2) (by dsimp; positivity)) using 1
        · rfl
        · dsimp [f,g]; field_simp; ring).hasDerivWithinAt
    · intro x _
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((continuous_id.mul ((contJ 0).pow 2 |>.add ((contJ 1).pow 2))).continuousOn)
  refine ⟨max 0 (max B (2*F 1)), le_max_left .., fun x hx ↦ ?_⟩
  rcases le_total x 1 with hs | hl
  · exact (le_abs_self _).trans ((hB x ⟨hx,hs⟩).trans ((le_max_left ..).trans (le_max_right ..)))
  · have h := hanti (show (1:ℝ) ∈ Ici 1 from le_rfl) hl hl
    have hr : 0 ≤ f x ^ 2 / (2*x) := by positivity
    change x * (f x^2+g x^2) ≤ _
    apply le_trans _ ((le_max_right B (2*F 1)).trans (le_max_right ..))
    change x*(f x^2+g x^2) - f x*g x + f x^2/(2*x) ≤ F 1 at h
    nlinarith [sq_nonneg (f x-g x), mul_nonneg (sub_nonneg.mpr hl)
      (add_nonneg (sq_nonneg (f x)) (sq_nonneg (g x)))]

private theorem radial_square_nat :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (R : ℝ), 0 ≤ R →
      (∫ x in 0..R, x * J m x ^ 2) ≤ C * R := by
  obtain ⟨C,hC,hs⟩ := seed_bound
  refine ⟨C,hC, fun m ↦ ?_⟩
  have base (m : ℤ) (hm : m = 0 ∨ m = 1) (R : ℝ) (hR : 0 ≤ R) :
      (∫ x in 0..R, x * J m x ^ 2) ≤ C * R := by
    calc
      _ ≤ ∫ _ in 0..R, C := by
        apply intervalIntegral.integral_mono_on hR
          ((continuous_id.mul ((contJ m).pow 2)).intervalIntegrable ..) intervalIntegrable_const
        intro x hx
        change x * J m x ^ 2 ≤ C
        obtain rfl | rfl := hm <;>
          nlinarith only [hs x hx.1, mul_nonneg hx.1 (sq_nonneg (J 0 x)),
            mul_nonneg hx.1 (sq_nonneg (J 1 x))]
      _ = C * R := by simp [mul_comm]
  induction m using Nat.twoStepInduction with
  | zero => exact base 0 (Or.inl rfl)
  | one => exact base 1 (Or.inr rfl)
  | more n ih _ =>
    intro R hR
    let k : ℤ := n+1
    have hk : k ≠ 0 := by dsimp [k]; omega
    have hzero : J k 0 = 0 := by
      simp [J, besselJ_zero, hk]
    have h := radial_square_order_step (f := J (k-1)) (g := J k) (h := J (k+1)) k R hR
      (contJ _) (contJ _) (contJ _) hzero (fun x _ ↦ hasDerivAt_besselJ_re_adjacent k x)
      (fun x _ ↦ besselJ_re_adjacent_sum k x)
    have hstep : (∫ x in 0..R, x * J (k+1) x ^ 2) ≤ ∫ x in 0..R, x * J (k-1) x ^ 2 := by
      rw [h]
      exact sub_le_self _ (by dsimp [k]; positivity)
    have h₁ : k-1 = n := by dsimp [k]; omega
    have h₂ : k+1 = (↑(n+2 : ℕ) : ℤ) := by dsimp [k]; omega
    rw [h₁,h₂] at hstep
    exact hstep.trans (ih R hR)

private theorem norm_bessel_eq (m : ℤ) (x : ℝ) : ‖besselJ m x‖ = |J m x| := by
  rw [J, besselJ_eq_integral_cos, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs]

private theorem norm_bessel_natAbs (m : ℤ) (x : ℝ) :
    ‖besselJ m x‖ = ‖besselJ (m.natAbs : ℤ) x‖ := by
  have he : (m.natAbs : ℤ) = m ∨ (m.natAbs : ℤ) = -m := by omega
  rcases he with h | h
  · rw [h]
  · rw [h, Int.cast_neg, besselJ_neg_int, norm_mul]
    simp

/-- Corollary A.3. The same linear radial integral bound works for all
integer orders and all nonnegative radii. -/
theorem besselJ_radial_square_integral_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℤ) (R : ℝ), 0 ≤ R →
      (∫ x in 0..R, x * ‖besselJ m x‖ ^ 2) ≤ C * R := by
  obtain ⟨C,hC,h⟩ := radial_square_nat
  refine ⟨C,hC,fun m R hR ↦ ?_⟩
  simpa only [norm_bessel_natAbs m, norm_bessel_eq, sq_abs] using
    (h m.natAbs R hR)

/-- Corollary A.4. At radii at least twice the order the mode is uniformly
bounded at the fixed-order asymptotic scale. -/
theorem besselJ_uniform_bound_of_two_mul_order_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℤ) (r : ℝ), 2 * |(m : ℝ)| ≤ r →
      √r * ‖besselJ m r‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := besselJ_radial_square_integral_le
  refine ⟨√(8*C/3) + 1, by positivity, fun m r hr ↦ ?_⟩
  have hr₀ : 0 ≤ r := (by positivity : 0 ≤ 2*|(m:ℝ)|).trans hr
  rcases hr₀.eq_or_lt with hzero | hpos
  · subst r
    simp; positivity
  have hid := radial_square_boundary_identity (f := J m) (g := J (m+1)) m r hpos.le
    (contJ _) (contJ _) (fun x hx ↦ (J_deriv_pair m hx).1)
    (fun x hx ↦ (J_deriv_pair m hx).2)
  have hI := h m r hpos.le
  simp only [norm_bessel_eq, sq_abs] at hI
  rw [norm_bessel_eq]
  exact (sqrt_mul_abs_le_of_radial_square hpos hC hr hI hid).trans (by linarith)

/-- Absolute bound from the cosine integral in (A.8). -/
theorem norm_besselJ_int_le_one (m : ℤ) (r : ℝ) : ‖besselJ m r‖ ≤ 1 := by
  rw [besselJ_eq_integral_cos, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_of_pos Real.pi_pos, div_le_one Real.pi_pos]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := Real.pi) (C := (1 : ℝ))
    (f := fun t : ℝ ↦ Real.cos (r * Real.sin t - m * t))
    (fun t _ ↦ Real.abs_cos_le_one _)
  simpa [Real.norm_eq_abs, abs_of_pos Real.pi_pos] using h

/-- Corollary A.2, with the derivative in the real radial variable. -/
theorem besselJ_value_and_derivative_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℤ) (r : ℝ), 0 < r →
      ‖besselJ m r‖ ≤ C * (1 + |(m : ℝ)|) / √r ∧
      |deriv (fun x : ℝ ↦ (besselJ m x).re) r| ≤ C * (1 + |(m : ℝ)|) / √r := by
  obtain ⟨K,hK,hbound⟩ := besselJ_uniform_bound_of_two_mul_order_le
  let B := max 1 K
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left ..)
  have hv (m : ℤ) (r : ℝ) (hr : 0 < r) : √r * ‖besselJ m r‖ ≤ B * (1 + |(m : ℝ)|) := by
    rcases le_or_gt (2*|(m:ℝ)|) r with h | h
    · nlinarith [hbound m r h, show K ≤ B from le_max_right ..,
        mul_nonneg hB.le (abs_nonneg (m:ℝ))]
    · have hs : √r ≤ 1 + |(m : ℝ)| := by
        apply (Real.sqrt_le_left (by positivity)).mpr
        nlinarith [sq_nonneg |(m:ℝ)|]
      calc _ ≤ √r * 1 := mul_le_mul_of_nonneg_left (norm_besselJ_int_le_one m r) (Real.sqrt_nonneg _)
           _ ≤ 1 + |(m : ℝ)| := by simpa using hs
           _ ≤ B * (1 + |(m : ℝ)|) := le_mul_of_one_le_left (by positivity) (le_max_left ..)
  refine ⟨2*B,by positivity,fun m r hr ↦ ⟨?_,?_⟩⟩
  · apply (le_div_iff₀ (Real.sqrt_pos.mpr hr)).mpr
    nlinarith [hv m r hr, mul_nonneg hB.le (abs_nonneg (m:ℝ))]
  · rw [(hasDerivAt_besselJ_re_adjacent m r).deriv, abs_div, abs_of_pos (by norm_num : 0 < (2:ℝ))]
    apply (le_div_iff₀ (Real.sqrt_pos.mpr hr)).mpr
    have h₁ := hv (m-1) r hr
    have h₂ := hv (m+1) r hr
    rw [norm_bessel_eq] at h₁ h₂
    simp only [Int.cast_sub,Int.cast_one,Int.cast_add] at h₁ h₂
    have ha : |(m:ℝ)-1| ≤ |(m:ℝ)|+1 := by simpa using abs_sub (m:ℝ) 1
    have hb : |(m:ℝ)+1| ≤ |(m:ℝ)|+1 := by simpa using abs_add_le (m:ℝ) 1
    change |J (m-1) r - J (m+1) r| / 2 * √r ≤ _
    nlinarith only [mul_le_mul_of_nonneg_left (abs_sub (J (m-1) r) (J (m+1) r)) (Real.sqrt_nonneg r),
      mul_le_mul_of_nonneg_left ha hB.le, mul_le_mul_of_nonneg_left hb hB.le, h₁,h₂,
      mul_nonneg hB.le (abs_nonneg (m:ℝ))]

end CriticalPoint
