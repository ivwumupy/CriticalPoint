module

public import CriticalPoint.Analysis.AngularCoefficientRecovery
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! The cosine projection identity (7.3) for the quadratic angular coefficients. -/

public section
open intervalIntegral Real MeasureTheory

namespace CriticalPoint

private theorem even_cos_integral (p : ℤ) :
    (∫ t in (0 : ℝ)..π/2, cos ((2 * (p : ℝ)) * t)) = if p = 0 then π/2 else 0 := by
  split_ifs with hp
  · simp [hp]
  · have he := mul_integral_comp_mul_left (a := 0) (b := π/2) (f := Real.cos)
      (c := 2 * (p : ℝ))
    rw [mul_zero, show 2 * (p : ℝ) * (π / 2) = (p : ℝ) * π by ring, integral_cos,
      Real.sin_int_mul_pi, Real.sin_zero, sub_zero] at he
    exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hp))

private theorem paired_cos_integral (p a b : ℤ) :
    (∫ t in (0 : ℝ)..π/2, cos (((2*p-a-b : ℤ) : ℝ)*t) * cos (((a-b : ℤ) : ℝ)*t)) =
      (if p = a then π/4 else 0) + (if p = b then π/4 else 0) := by
  let f (n : ℤ) (t : ℝ) := cos ((2 * (n : ℝ)) * t)
  have h (t : ℝ) : cos (((2*p-a-b : ℤ) : ℝ)*t) * cos (((a-b : ℤ) : ℝ)*t) =
      (f (p-a) t + f (p-b) t) / 2 := by
    dsimp [f]
    rw [show 2 * ((p-a : ℤ) : ℝ) * t = ((2*p-a-b : ℤ) : ℝ)*t - ((a-b : ℤ) : ℝ)*t by
      push_cast; ring, show 2 * ((p-b : ℤ) : ℝ) * t =
      ((2*p-a-b : ℤ) : ℝ)*t + ((a-b : ℤ) : ℝ)*t by push_cast; ring, cos_sub, cos_add]
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by dsimp [f]; fun_prop) _ _)
    (Continuous.intervalIntegrable (by dsimp [f]; fun_prop) _ _)]
  simp only [f, even_cos_integral, sub_eq_zero]
  split_ifs <;> ring

private theorem paired_cos_hasSum (c : ℤ → ℂ) (a b : ℤ) :
    HasSum (fun p : ℤ ↦ c p * c (a+b-p) *
      ((∫ t in (0 : ℝ)..π/2, cos (((2*p-a-b : ℤ) : ℝ)*t) * cos (((a-b : ℤ) : ℝ)*t)) : ℝ))
      ((π/2 : ℝ) * (c a * c b)) := by
  classical
  have h (p : ℤ) : c p * c (a+b-p) *
      ((∫ t in (0 : ℝ)..π/2, cos (((2*p-a-b : ℤ) : ℝ)*t) * cos (((a-b : ℤ) : ℝ)*t)) : ℝ) =
      (if p = a then ((π/4 : ℝ) : ℂ) * (c a * c b) else 0) +
      (if p = b then ((π/4 : ℝ) : ℂ) * (c a * c b) else 0) := by
    rw [paired_cos_integral]
    split_ifs <;> push_cast <;> simp_all <;> ring
  simp_rw [h]
  convert (hasSum_ite_eq a (((π / 4 : ℝ) : ℂ) * (c a * c b))).add
    (hasSum_ite_eq b (((π / 4 : ℝ) : ℂ) * (c a * c b))) using 1
  push_cast; ring

private theorem weighted_cos_identity (x t : ℝ) :
    cos (x - 4*t) - 2 * cos x + cos (x + 4*t) =
      -4 * sin (2*t)^2 * cos x := by
  rw [cos_sub, cos_add, show 4*t = 2*(2*t) by ring, cos_two_mul]
  linear_combination 4 * cos x * (Real.sin_sq_add_cos_sq (2*t))

private noncomputable def angularMoment (p k l : ℤ) : ℝ :=
  ∫ t in (0 : ℝ)..π/2, cos (((2*p-k : ℤ) : ℝ)*t) * cos ((l : ℝ)*t)

private theorem angularMoment_hasSum (c : ℤ → ℂ) (a b k l : ℤ)
    (hk : a+b = k) (hl : a-b = l) :
    HasSum (fun p : ℤ ↦ c p * c (k-p) * (angularMoment p k l : ℂ))
      ((π/2 : ℝ) * (c a * c b)) := by
  subst k l
  simpa only [angularMoment, sub_sub] using paired_cos_hasSum c a b

/-- Equation (7.3). The family of integral coefficients has finite support
by cosine orthogonality, so no decay of the angular data is needed. -/
theorem hasSum_angularProduct_integral (c : ℤ → ℂ) (m j : ℤ) :
    HasSum (fun p : ℤ ↦ (-(8 / (π : ℂ))) * c p * c (m+j-4-p) *
      ((∫ t in (0 : ℝ)..π/2, sin (2*t)^2 * cos (((2*p-(m+j-4) : ℤ) : ℝ)*t) *
        cos (((m-j : ℤ) : ℝ)*t)) : ℝ)) (angularProductColumn c j m) := by
  let k := m+j-4
  let l := m-j
  have h₁ := angularMoment_hasSum c (m-4) j k (l-4) (by dsimp [k]; omega) (by dsimp [l]; omega)
  have h₂ := angularMoment_hasSum c (m-2) (j-2) k l (by dsimp [k]; omega) (by dsimp [l]; omega)
  have h₃ := angularMoment_hasSum c m (j-4) k (l+4) (by dsimp [k]; omega) (by dsimp [l]; omega)
  have h := (((h₁.sub (h₂.mul_left (2 : ℂ))).add h₃)).mul_left (2 / (π : ℂ))
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  convert h.congr_fun (g := fun p : ℤ ↦ -(8 / (π : ℂ)) * c p * c (m+j-4-p) *
      ((∫ t in (0 : ℝ)..π/2, sin (2*t)^2 * cos (((2*p-(m+j-4) : ℤ) : ℝ)*t) *
        cos (((m-j : ℤ) : ℝ)*t)) : ℝ)) ?_ using 1
  · unfold angularProductColumn
    push_cast
    field_simp
  · intro p
    let F (n : ℤ) (t : ℝ) := cos (((2*p-k : ℤ) : ℝ)*t) * cos ((n : ℝ)*t)
    have hF (n : ℤ) : IntervalIntegrable (F n) volume 0 (π/2) :=
      Continuous.intervalIntegrable (by dsimp [F]; fun_prop) _ _
    have htrig (t : ℝ) : (F (l-4) t - 2 * F l t + F (l+4) t) =
        -4 * (sin (2*t)^2 * cos (((2*p-k : ℤ) : ℝ)*t) * cos ((l : ℝ)*t)) := by
      dsimp only [F]
      simp only [Int.cast_sub l, Int.cast_add l, Int.cast_ofNat, sub_mul, add_mul]
      linear_combination cos (((2*p-k : ℤ) : ℝ)*t) * weighted_cos_identity ((l : ℝ)*t) t
    have hm : angularMoment p k (l-4) - 2 * angularMoment p k l + angularMoment p k (l+4) =
        -4 * (∫ t in (0 : ℝ)..π/2, sin (2*t)^2 * cos (((2*p-k : ℤ) : ℝ)*t) *
          cos ((l : ℝ)*t)) := by
      change (∫ t in (0 : ℝ)..π/2, F (l-4) t) -
        2 * (∫ t in (0 : ℝ)..π/2, F l t) + (∫ t in (0 : ℝ)..π/2, F (l+4) t) = _
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (hF _) ((hF _).const_mul _),
        ← intervalIntegral.integral_add ((hF _).sub ((hF _).const_mul _)) (hF _)]
      simp_rw [htrig]
      rw [intervalIntegral.integral_const_mul]
    have hm' := congrArg Complex.ofReal hm
    simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_neg, Complex.ofReal_ofNat] at hm'
    change -(8 / (π : ℂ)) * c p * c (k-p) * _ =
      (2 / (π : ℂ)) * ((c p * c (k-p) * _ - 2 * (c p * c (k-p) * _)) + c p * c (k-p) * _)
    dsimp only [k,l] at hm' ⊢
    linear_combination -(2 / (π : ℂ)) * c p * c (m+j-4-p) * hm'

end CriticalPoint
