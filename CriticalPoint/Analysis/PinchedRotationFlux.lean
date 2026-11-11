module

public import CriticalPoint.Analysis.PeriodicRotation
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Vanishing of a pinched periodic rotation flux

Gu–Yau, Theorem 5.4, pp. 17–18, passes from cutoff flux estimates on a selected
disk to zero circular flux. In the source application, `q` is the circular flux
density `r * partial_nu(w)` and the angular velocity of the absolutely continuous
unit rotation is `2 * q`. The functions `qj` are the cutoff-square truncations.

This module proves the vanishing of the actual integral, not a consequence of
assumed zero flux or assumed quantization. Interval dominated convergence gives
convergence of the cutoff integrals. Their fixed closed bound passes to the
limit, so the actual flux has absolute value at most `δ < pi`. Applying
`periodic_rotation_integral_quantized` to the coefficient `2 * q` makes the flux
an integer multiple of `pi`; the strict bound forces that integer to vanish.

The components remain absolutely continuous, the coefficients and dominating
function are only interval-integrable, and the ODE and convergence hypotheses
hold only almost everywhere on `uIcc 0 T`. Either interval orientation is allowed,
and the unit norm is required only initially. A single uniform margin below pi
is essential: cutoff bounds individually below pi need not give a strict bound
on their limit. Disk selection, Sobolev slicing, and constructing the cutoff
estimates are independent prerequisites, not additional conclusions here.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

open MeasureTheory Set Filter
open scoped Topology

namespace CriticalPoint

/-- Actual flux of a closed AC unit rotation vanishes when dominated cutoff
fluxes converge to it and stay uniformly within a fixed margin below pi. -/
theorem periodic_rotation_flux_eq_zero_of_dominated_pinching
    {a b q B : ℝ → ℝ} {qj : ℕ → ℝ → ℝ} {T δ : ℝ}
    (ha : AbsolutelyContinuousOnInterval a 0 T)
    (hb : AbsolutelyContinuousOnInterval b 0 T)
    (hq : IntervalIntegrable q volume 0 T)
    (haT : a T = a 0) (hbT : b T = b 0)
    (hunit : a 0 ^ 2 + b 0 ^ 2 = 1)
    (hode : ∀ᵐ t, t ∈ uIcc 0 T →
      HasDerivAt a ((2 * q t) * b t) t ∧ HasDerivAt b (-((2 * q t) * a t)) t)
    (hqj : ∀ j, IntervalIntegrable (qj j) volume 0 T)
    (hB : IntervalIntegrable B volume 0 T)
    (hbound : ∀ j, ∀ᵐ t, t ∈ uIcc 0 T → ‖qj j t‖ ≤ B t)
    (hlim : ∀ᵐ t, t ∈ uIcc 0 T → Tendsto (fun j ↦ qj j t) atTop (𝓝 (q t)))
    (hpinch : ∀ j, |∫ t in 0..T, qj j t| ≤ δ)
    (hδ : δ < Real.pi) :
    (∫ t in 0..T, q t) = 0 := by
  have hconv : Tendsto (fun j ↦ ∫ t in 0..T, qj j t) atTop
      (𝓝 (∫ t in 0..T, q t)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence B
      (Eventually.of_forall fun j ↦ (hqj j).def'.aestronglyMeasurable) ?_ hB ?_
    · refine Eventually.of_forall fun j ↦ ?_
      filter_upwards [hbound j] with t ht hmem
      exact ht (uIoc_subset_uIcc hmem)
    · filter_upwards [hlim] with t ht hmem
      exact ht (uIoc_subset_uIcc hmem)
  have hle : |∫ t in 0..T, q t| ≤ δ := le_of_tendsto' hconv.abs hpinch
  obtain ⟨k, hk⟩ := periodic_rotation_integral_quantized
    ha hb (hq.const_mul 2) haT hbT hunit hode
  rw [intervalIntegral.integral_const_mul] at hk
  have hvalue : (∫ t in 0..T, q t) = (k : ℝ) * Real.pi := by nlinarith [hk]
  have hkabs : |(k : ℝ)| < 1 := by
    apply (mul_lt_iff_lt_one_left Real.pi_pos).mp
    simpa only [hvalue, abs_mul, abs_of_pos Real.pi_pos] using hle.trans_lt hδ
  have hkzero : k = 0 := by
    apply Int.abs_lt_one_iff.mp
    exact_mod_cast hkabs
  simpa only [hkzero, Int.cast_zero, zero_mul] using hvalue

end CriticalPoint
