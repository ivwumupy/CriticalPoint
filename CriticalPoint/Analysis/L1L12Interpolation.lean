module

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.NormNum

/-!
# Epsilon interpolation between actual L1 and L12 seminorms

For any measure and any a.e. strongly measurable real function, its native
L12/7 seminorm is at most epsilon times its L12 seminorm plus epsilon^(-5/6)
times its L1 seminorm, for every positive real epsilon. The coefficient is
independent of the function. No finite-measure or finite-seminorm assumption
is needed, and no seminorm is converted to a real number.

Native Holder for the two powers of the pointwise extended norm gives the
interpolation weights 6/11 on L1 and 5/11 on L12. Weighted arithmetic/geometric
mean, applied to the rescaled seminorms epsilon^(-5/6) * L1 and epsilon * L12,
gives the epsilon estimate. Only the positive finite scalar epsilon is used
when cancelling powers; zero and infinite seminorms remain covered. Real
conversion occurs solely to verify finite rational Holder exponents.

This is the lower-order-term absorption needed to combine the actual
inhomogeneous surface Sobolev estimate with mean-zero L1 Poincare, yielding
Gu–Yau's homogeneous Sobolev–Poincare estimate at p=12/7, Eq. (2.10).
No global surface estimate is assumed or proved in this scalar module.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace CriticalPoint

private theorem l1l12_interpolation_bound
    {X : Type*} [MeasurableSpace X] {μ : Measure X} (f : X → ℝ)
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f (12 / 7) μ ≤ eLpNorm f 1 μ ^ (6 / 11 : ℝ) *
      eLpNorm f 12 μ ^ (5 / 11 : ℝ) := by
  let : ENNReal.HolderTriple (11 / 6 : ℝ≥0∞) (132 / 5) (12 / 7) := by
    apply ENNReal.HolderTriple.of_toReal
    constructor <;> norm_num
  have hprod : (fun x ↦ ‖f x‖ₑ ^ (6 / 11 : ℝ)) *
      (fun x ↦ ‖f x‖ₑ ^ (5 / 11 : ℝ)) = (fun x ↦ ‖f x‖ₑ) := by
    funext x
    change ‖f x‖ₑ ^ (6 / 11 : ℝ) * ‖f x‖ₑ ^ (5 / 11 : ℝ) = ‖f x‖ₑ
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)]
    norm_num
  have h := eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal
    (p := (11 / 6 : ℝ≥0∞)) (q := (132 / 5 : ℝ≥0∞)) (r := (12 / 7 : ℝ≥0∞))
    ((hf.enorm.pow_const (6 / 11 : ℝ)).aestronglyMeasurable)
    ((hf.enorm.pow_const (5 / 11 : ℝ)).aestronglyMeasurable)
  rw [hprod, eLpNorm_enorm f hf,
    eLpNorm_enorm_rpow f hf (by norm_num : (0 : ℝ) < 6 / 11),
    eLpNorm_enorm_rpow f hf (by norm_num : (0 : ℝ) < 5 / 11)] at h
  have h₁ : (11 / 6 : ℝ≥0∞) * (6 / 11) = 1 := by
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    norm_num
  have h₁₂ : (132 / 5 : ℝ≥0∞) * (5 / 11) = 12 := by
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    norm_num
  norm_num [ENNReal.ofReal_div_of_pos] at h
  rwa [h₁, h₁₂] at h

private theorem l1l12_scaled_young (x y : ℝ≥0∞) {ε : ℝ} (hε : 0 < ε) :
    x ^ (6 / 11 : ℝ) * y ^ (5 / 11 : ℝ) ≤
      ENNReal.ofReal ε * y + ENNReal.ofReal (ε ^ (-(5 / 6) : ℝ)) * x := by
  let e : ℝ≥0∞ := ENNReal.ofReal ε
  have he0 : e ≠ 0 := (ENNReal.ofReal_pos.mpr hε).ne'
  have hefin : e ≠ ∞ := ENNReal.ofReal_ne_top
  have hscale : (e ^ (-(5 / 6) : ℝ) * x) ^ (6 / 11 : ℝ) *
      (e * y) ^ (5 / 11 : ℝ) = x ^ (6 / 11 : ℝ) * y ^ (5 / 11 : ℝ) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 6 / 11),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 5 / 11),
      ← ENNReal.rpow_mul]
    calc
      e ^ ((-(5 / 6) : ℝ) * (6 / 11)) * x ^ (6 / 11 : ℝ) *
          (e ^ (5 / 11 : ℝ) * y ^ (5 / 11 : ℝ)) =
          (e ^ ((-(5 / 6) : ℝ) * (6 / 11)) * e ^ (5 / 11 : ℝ)) *
            (x ^ (6 / 11 : ℝ) * y ^ (5 / 11 : ℝ)) := by ac_rfl
      _ = x ^ (6 / 11 : ℝ) * y ^ (5 / 11 : ℝ) := by
        rw [← ENNReal.rpow_add _ _ he0 hefin]
        norm_num
  have h := ENNReal.geom_mean_le_arith_mean2_weighted
    (6 / 11 : ℝ≥0) (5 / 11 : ℝ≥0) (e ^ (-(5 / 6) : ℝ) * x) (e * y) (by norm_num)
  norm_num only [NNReal.coe_div, NNReal.coe_ofNat, ENNReal.coe_div, ENNReal.coe_ofNat] at h
  rw [hscale] at h
  calc
    x ^ (6 / 11 : ℝ) * y ^ (5 / 11 : ℝ) ≤
        (6 / 11 : ℝ≥0∞) * (e ^ (-(5 / 6) : ℝ) * x) + (5 / 11 : ℝ≥0∞) * (e * y) := h
    _ ≤ 1 * (e ^ (-(5 / 6) : ℝ) * x) + 1 * (e * y) :=
      add_le_add (mul_le_mul_left
        ((ENNReal.div_le_iff (by norm_num) (by norm_num)).mpr (by norm_num) :
          (6 / 11 : ℝ≥0∞) ≤ 1) _)
        (mul_le_mul_left
          ((ENNReal.div_le_iff (by norm_num) (by norm_num)).mpr (by norm_num) :
            (5 / 11 : ℝ≥0∞) ≤ 1) _)
    _ = ENNReal.ofReal ε * y + ENNReal.ofReal (ε ^ (-(5 / 6) : ℝ)) * x := by
      rw [one_mul, one_mul, ENNReal.ofReal_rpow_of_pos hε]
      exact add_comm _ _

/-- Epsilon interpolation from actual L1 and L12 seminorms to L12/7. The measure
and the three seminorms need not be finite. -/
theorem eLpNorm_twelveSevenths_le_epsilon_twelve_add_one
    {X : Type*} [MeasurableSpace X] {μ : Measure X} (f : X → ℝ)
    (hf : AEStronglyMeasurable f μ) {ε : ℝ} (hε : 0 < ε) :
    eLpNorm f (12 / 7) μ ≤ ENNReal.ofReal ε * eLpNorm f 12 μ +
      ENNReal.ofReal (ε ^ (-(5 / 6) : ℝ)) * eLpNorm f 1 μ :=
  (l1l12_interpolation_bound f hf).trans (l1l12_scaled_young _ _ hε)

end CriticalPoint
