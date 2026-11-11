module

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Smooth Lipschitz approximation with convergence at C1 points

A globally `L`-Lipschitz real function admits smooth approximations with the same
Lipschitz constant, uniform value error at most `L / (n + 1)`, and derivative
convergence at every point where it is C1. This is the scalar mollification
input to the piecewise C1 approximation used for Gu–Yau, `critical-points.pdf`,
Proposition 2.2, equation (2.6), pp. 3–4. The separate piecewise approximation
also corrects derivatives at its finitely many corners.

Convolve with nonnegative normalized smooth bumps of outer radius `1 / (n + 1)`.
Integrating the original difference bound preserves the Lipschitz constant;
`ContDiffBump.dist_normed_convolution_le` bounds the value error. Smoothness comes
from the compactly supported smooth kernel, so no global differentiability of
the original function is required.

At a C1 point, a cutoff produces a compactly supported globally C1 function
agreeing with the original on a neighborhood. For sufficiently small kernels,
their convolutions also agree on a neighborhood. Differentiate the convolution
with this C1 function using `HasCompactSupport.hasDerivAt_convolution_right`,
then apply the normalized approximate identity theorem to its continuous
derivative. This establishes convergence at every C1 point.
-/

public section

open Filter Set Function MeasureTheory ContinuousLinearMap Metric
open scoped Topology ContDiff Convolution NNReal

namespace CriticalPoint

private theorem normed_convolution_lipschitz (φ : ContDiffBump (0 : ℝ))
    (G : ℝ → ℝ) (L : ℝ≥0) (hG : LipschitzWith L G) :
    LipschitzWith L (φ.normed volume ⋆[lsmul ℝ ℝ, volume] G) := by
  have hint (x : ℝ) :
      ConvolutionExistsAt (φ.normed volume) G x (lsmul ℝ ℝ) volume :=
    φ.hasCompactSupport_normed.convolutionExists_left
      (lsmul ℝ ℝ) φ.continuous_normed hG.continuous.locallyIntegrable x
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, convolution_def, convolution_def, ← integral_sub (hint x) (hint y)]
  calc
    _ ≤ ∫ t, φ.normed volume t * ((L : ℝ) * dist x y) := by
      apply norm_integral_le_of_norm_le (φ.integrable_normed.mul_const _)
      apply Eventually.of_forall
      intro t
      simp only [lsmul_apply, smul_eq_mul, ← mul_sub, norm_mul,
        Real.norm_of_nonneg (φ.nonneg_normed t)]
      apply mul_le_mul_of_nonneg_left _ (φ.nonneg_normed t)
      simpa only [dist_eq_norm, sub_sub_sub_cancel_right] using hG.dist_le_mul (x - t) (y - t)
    _ = (L : ℝ) * dist x y := by rw [integral_mul_const, φ.integral_normed, one_mul]

private theorem local_compact_c1 (G : ℝ → ℝ) (x : ℝ) (hG : ContDiffAt ℝ 1 G x) :
    ∃ H : ℝ → ℝ, HasCompactSupport H ∧ ContDiff ℝ 1 H ∧ H =ᶠ[𝓝 x] G := by
  obtain ⟨r, hr, hrG⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hG.eventually (by simp))
  let φ : ContDiffBump x := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  refine ⟨fun y ↦ φ y * G y, φ.hasCompactSupport.mul_right, ?_, ?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ tsupport φ
    · have hy' : y ∈ closedBall x r := by simpa only [φ.tsupport_eq] using hy
      exact φ.contDiff.contDiffAt.mul (hrG hy')
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
      simp only [Pi.zero_apply] at hz
      simp only [hz, zero_mul]
  · filter_upwards [φ.eventuallyEq_one] with y hy
    simp only [Pi.one_apply] at hy
    simp only [hy, one_mul]

private theorem convolution_eventuallyEq (φ : ContDiffBump (0 : ℝ))
    (G H : ℝ → ℝ) (x ε : ℝ) (hε : 0 < ε)
    (hGH : ∀ y ∈ ball x ε, G y = H y) (hφ : φ.rOut < ε / 2) :
    (φ.normed volume ⋆[lsmul ℝ ℝ, volume] G) =ᶠ[𝓝 x]
      (φ.normed volume ⋆[lsmul ℝ ℝ, volume] H) := by
  filter_upwards [ball_mem_nhds x (half_pos hε)] with y hy
  apply integral_congr_ae
  apply Eventually.of_forall
  intro t
  dsimp only
  by_cases ht : φ.normed volume t = 0
  · simp only [ht, lsmul_apply, zero_smul]
  · have ht' : ‖t‖ < φ.rOut := by
      have hts : t ∈ support (φ.normed volume) := ht
      rw [φ.support_normed_eq] at hts
      simpa only [mem_ball, dist_zero_right] using hts
    have hyt : y - t ∈ ball x ε := by
      calc
        dist (y - t) x ≤ dist (y - t) y + dist y x := dist_triangle _ _ _
        _ = ‖t‖ + dist y x := by simp [dist_eq_norm]
        _ < ε / 2 + ε / 2 := add_lt_add (ht'.trans hφ) hy
        _ = ε := add_halves ε
    rw [hGH (y - t) hyt]

private theorem mollified_deriv_tendsto (φ : ℕ → ContDiffBump (0 : ℝ))
    (hφ : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0))
    (G : ℝ → ℝ) (x : ℝ) (hG : ContDiffAt ℝ 1 G x) :
    Tendsto (fun n ↦ deriv ((φ n).normed volume ⋆[lsmul ℝ ℝ, volume] G) x)
      atTop (𝓝 (deriv G x)) := by
  obtain ⟨H, hHsupp, hH, hHG⟩ := local_compact_c1 G x hG
  obtain ⟨ε, hε, hεGH⟩ := Metric.eventually_nhds_iff.mp hHG
  have hsmall : ∀ᶠ n in atTop, (φ n).rOut < ε / 2 :=
    hφ.eventually (gt_mem_nhds (half_pos hε))
  have heq : ∀ᶠ n in atTop,
      deriv ((φ n).normed volume ⋆[lsmul ℝ ℝ, volume] G) x =
        ((φ n).normed volume ⋆[lsmul ℝ ℝ, volume] deriv H) x := by
    filter_upwards [hsmall] with n hn
    have hloc := convolution_eventuallyEq (φ n) G H x ε hε
      (fun y hy ↦ (hεGH hy).symm) hn
    rw [hloc.deriv_eq]
    exact (hHsupp.hasDerivAt_convolution_right (lsmul ℝ ℝ)
      (φ n).continuous_normed.locallyIntegrable hH x).deriv
  rw [← hHG.deriv_eq]
  exact ((ContDiffBump.convolution_tendsto_right_of_continuous hφ
    hH.continuous_deriv_one x).congr' (Filter.EventuallyEq.symm heq))

/-- Globally Lipschitz real functions have smooth approximations preserving their
Lipschitz constant, with the stated uniform error and derivative convergence at
every point where the original function is C1. -/
theorem exists_contDiff_approximation_lipschitz
    (G : ℝ → ℝ) (L : ℝ≥0) (hG : LipschitzWith L G) :
    ∃ g : ℕ → ℝ → ℝ,
      (∀ n, ContDiff ℝ ∞ (g n)) ∧
      (∀ n, LipschitzWith L (g n)) ∧
      (∀ n x, ‖g n x - G x‖ ≤ (L : ℝ) / ((n : ℝ) + 1)) ∧
      (∀ x, ContDiffAt ℝ 1 G x →
        Tendsto (fun n ↦ deriv (g n) x) atTop (𝓝 (deriv G x))) := by
  let r : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  let φ : ℕ → ContDiffBump (0 : ℝ) := fun n ↦
    ⟨r n / 2, r n, half_pos (hr n), half_lt_self (hr n)⟩
  refine ⟨fun n ↦ (φ n).normed volume ⋆[lsmul ℝ ℝ, volume] G, ?_, ?_, ?_, ?_⟩
  · intro n
    exact (φ n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      (φ n).contDiff_normed hG.continuous.locallyIntegrable
  · intro n
    exact normed_convolution_lipschitz (φ n) G L hG
  · intro n x
    have hbound : ∀ y ∈ ball x (φ n).rOut,
        dist (G y) (G x) ≤ (L : ℝ) * r n := by
      intro y hy
      exact (hG.dist_le_mul y x).trans
        (mul_le_mul_of_nonneg_left hy.le L.coe_nonneg)
    simpa only [dist_eq_norm, r, mul_one_div] using
      (φ n).dist_normed_convolution_le hG.continuous.aestronglyMeasurable hbound
  · intro x hx
    exact mollified_deriv_tendsto φ tendsto_one_div_add_atTop_nhds_zero_nat G x hx

end CriticalPoint
