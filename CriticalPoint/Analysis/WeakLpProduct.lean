module

public import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Tactic.NormNum

/-!
# Strong-L3 / weak-L3/2 product pairings

For an arbitrary measure, strong convergence of `vSeq` in real `L3` and weak
convergence of `wSeq` against every fixed real `L3` test imply convergence of
the actual Bochner pairings `∫ vSeq n * wSeq n`, provided the `L3/2` norms of
`wSeq` are uniformly bounded. The uniform bound is explicit; no finite-measure
hypothesis, identification of the whole Banach dual, or moving-test convergence
assumption is used.

Mathlib's `ContinuousLinearMap.lpPairing` is the genuine continuous bilinear
Hölder pairing, and `lpPairing_eq_integral` identifies its value with the
integral of representatives. Split the pairing into the fixed-`v` weak term
and the term pairing `vSeq n - v` with `wSeq n`. The latter is bounded in
absolute value by the pairing norm times `‖vSeq n - v‖ * C`, and hence tends
to zero. Integrability of all products is supplied by the Hölder construction.

This is the scalar strong–weak transfer for `v_j div F_j` in Gu–Yau,
Proposition 4.5 (`critical-points.pdf`, p. 15; extraction lines 819–834).
Its uniform norm hypothesis is precisely the estimate (4.6), extraction
lines 801–803. The separate weak-star product, distributional product rule,
and final transverse-rigidity assembly are not conclusions of this module.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

open MeasureTheory Filter
open scoped Topology ENNReal

namespace CriticalPoint

/-- A named local certificate for the norm topology on real `L3`. -/
local instance weakLpProduct_three_ge_one : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

private instance weakLpProduct_threeHalves_ge_one : Fact (1 ≤ (3 / 2 : ℝ≥0∞)) :=
  ⟨by
    rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]
    norm_num⟩

private instance weakLpProduct_three_threeHalves_conjugate :
    ENNReal.HolderConjugate (3 : ℝ≥0∞) (3 / 2) := by
  rw [ENNReal.holderConjugate_iff,
    ENNReal.inv_div (by norm_num) (by norm_num), ← one_div, ← ENNReal.add_div]
  norm_num [ENNReal.div_self]

/-- Strong L3 convergence permits moving tests in uniformly bounded weak L3/2 pairings. -/
theorem tendsto_integral_mul_of_strongLp_weakLp
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {vSeq : ℕ → Lp ℝ 3 μ} {v : Lp ℝ 3 μ}
    {wSeq : ℕ → Lp ℝ (3 / 2) μ} {w : Lp ℝ (3 / 2) μ} {C : ℝ}
    (hstrong : Tendsto vSeq atTop (𝓝 v))
    (hweak : ∀ φ : Lp ℝ 3 μ,
      Tendsto (fun n ↦ ∫ x, φ x * (wSeq n) x ∂μ) atTop
        (𝓝 (∫ x, φ x * w x ∂μ)))
    (hbound : ∀ n, ‖wSeq n‖ ≤ C) :
    Tendsto (fun n ↦ ∫ x, (vSeq n) x * (wSeq n) x ∂μ) atTop
      (𝓝 (∫ x, v x * w x ∂μ)) := by
  let B : Lp ℝ 3 μ →L[ℝ] Lp ℝ (3 / 2) μ →L[ℝ] ℝ :=
    (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ 3 (3 / 2)
  have hB (a : Lp ℝ 3 μ) (b : Lp ℝ (3 / 2) μ) :
      B a b = ∫ x, a x * b x ∂μ := by
    simpa only [B, ContinuousLinearMap.mul_apply'] using
      (ContinuousLinearMap.mul ℝ ℝ).lpPairing_eq_integral a b
  have hfixed : Tendsto (fun n ↦ B v (wSeq n)) atTop (𝓝 (B v w)) := by
    simpa only [hB] using hweak v
  have hnorm : Tendsto (fun n ↦ ‖B‖ * ‖vSeq n - v‖ * C) atTop (𝓝 0) := by
    simpa using (((hstrong.sub_const v).norm.const_mul ‖B‖).mul_const C)
  have herror : Tendsto (fun n ↦ B (vSeq n - v) (wSeq n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n ↦ ?_) hnorm
    exact (B.le_opNorm₂ (vSeq n - v) (wSeq n)).trans
      (mul_le_mul_of_nonneg_left (hbound n) (mul_nonneg (norm_nonneg B) (norm_nonneg _)))
  have hsum := herror.add hfixed
  simpa only [map_sub, sub_apply, sub_add_cancel, zero_add, hB] using hsum

end CriticalPoint
