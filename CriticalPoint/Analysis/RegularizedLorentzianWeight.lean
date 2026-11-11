module

public import CriticalPoint.Analysis.LogLorentzianWeight
public import CriticalPoint.Analysis.SmoothHalfLineExtension
import Mathlib.Tactic.Ring

/-!
# A smooth primitive for regularized logarithmic energy

For positive epsilon and R, the shifted arctangent primitive has derivative
`1 / ((s + eps) * (R^2 + (log (s + eps) - m)^2))` on the positive shifted
half-line. Subtracting its value at zero makes it vanish at zero while
preserving the bound from zero to pi/R for nonnegative s. A smooth extension
agrees on a neighborhood of the supplied compact energy interval, so both the
values and derivatives on that interval are retained.

The resulting globally smooth weight applies to finite-critical-set energy
estimates even when the energy is zero. The centering constant m is arbitrary;
no geometric regularity, weighted energy estimate, or normalization is assumed.
-/

open Filter Set
open scoped ContDiff Topology

noncomputable section
namespace CriticalPoint

private def shiftedPrimitive (eps R m s : ℝ) : ℝ :=
  (Real.arctan ((Real.log (s + eps) - m) / R) -
    Real.arctan ((Real.log eps - m) / R)) / R

private theorem shiftedPrimitive_contDiffAt (eps R m s : ℝ)
    (hs : 0 < s + eps) : ContDiffAt ℝ ∞ (shiftedPrimitive eps R m) s := by
  have hlog : ContDiffAt ℝ ∞ (fun t : ℝ ↦ Real.log (t + eps)) s :=
    (Real.contDiffAt_log.mpr hs.ne').comp s (contDiffAt_id.add contDiffAt_const)
  exact (((hlog.sub contDiffAt_const).div_const R).arctan.sub
    contDiffAt_const).div_const R

private theorem shiftedPrimitive_hasDerivAt (eps R m s : ℝ)
    (hR : 0 < R) (hs : 0 < s + eps) :
    HasDerivAt (shiftedPrimitive eps R m)
      (1 / ((s + eps) * (R ^ 2 + (Real.log (s + eps) - m) ^ 2))) s := by
  have hlog := ((Real.hasDerivAt_log hs.ne').comp s
    ((hasDerivAt_id s).add_const eps)).sub_const m
  have h := (((Real.hasDerivAt_arctan ((Real.log (s + eps) - m) / R)).comp s
    (hlog.div_const R)).sub_const (Real.arctan ((Real.log eps - m) / R))).div_const R
  change HasDerivAt (fun t : ℝ ↦ (Real.arctan ((Real.log (t + eps) - m) / R) -
    Real.arctan ((Real.log eps - m) / R)) / R) _ s
  convert h using 1
  · rfl
  · have hden : 0 < 1 + ((Real.log (s + eps) - m) / R) ^ 2 := by positivity
    have hdenR : 0 < R ^ 2 + (Real.log (s + eps) - m) ^ 2 := by positivity
    field_simp [hR.ne', hs.ne', hden.ne', hdenR.ne']

private theorem shiftedPrimitive_bounds (eps R m s : ℝ)
    (heps : 0 < eps) (hR : 0 < R) (hs : 0 ≤ s) :
    0 ≤ shiftedPrimitive eps R m s ∧ shiftedPrimitive eps R m s ≤ Real.pi / R := by
  change 0 ≤ (Real.arctan ((Real.log (s + eps) - m) / R) -
    Real.arctan ((Real.log eps - m) / R)) / R ∧ _
  constructor
  · apply div_nonneg _ hR.le
    apply sub_nonneg.mpr
    apply Real.arctan_mono
    exact div_le_div_of_nonneg_right
      (sub_le_sub_right (Real.log_le_log heps (by linarith)) m) hR.le
  · apply (div_le_div_iff_of_pos_right hR).mpr
    linarith [Real.arctan_lt_pi_div_two ((Real.log (s + eps) - m) / R),
      Real.neg_pi_div_two_lt_arctan ((Real.log eps - m) / R)]

/-- A globally smooth primitive for the centered, regularized logarithmic
Lorentzian weight, zero at the origin and bounded on the given energy range. -/
public theorem exists_regularizedLorentzianWeight (eps R m B : ℝ)
    (heps : 0 < eps) (hR : 0 < R) (hB : 0 ≤ B) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ F 0 = 0 ∧
      ∀ s ∈ Icc 0 B, (0 ≤ F s ∧ F s ≤ Real.pi / R) ∧
        deriv F s = 1 / ((s + eps) * (R ^ 2 + (Real.log (s + eps) - m) ^ 2)) := by
  have hP : ContDiffOn ℝ ∞ (shiftedPrimitive eps R m) (Ioi (-eps)) := by
    intro s hs
    exact (shiftedPrimitive_contDiffAt eps R m s (by linarith [show -eps < s from hs])).contDiffWithinAt
  obtain ⟨F, hF, hFP⟩ := exists_contDiff_extension_of_Ioi
    (shiftedPrimitive eps R m) (-eps) 0 B (by linarith) hB hP
  refine ⟨F, hF, ?_, ?_⟩
  · rw [(hFP 0 ⟨le_rfl, hB⟩).eq_of_nhds]
    simp [shiftedPrimitive]
  · intro s hs
    refine ⟨?_, ?_⟩
    · rw [(hFP s hs).eq_of_nhds]
      exact shiftedPrimitive_bounds eps R m s heps hR hs.1
    · rw [(hFP s hs).deriv_eq]
      exact (shiftedPrimitive_hasDerivAt eps R m s hR (by linarith [hs.1])).deriv

end CriticalPoint
