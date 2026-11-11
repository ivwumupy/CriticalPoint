module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A bounded primitive for the logarithmic Lorentzian weight

For positive `R`, `logLorentzianWeight R s` is
`(arctan (log s / R) + pi / 2) / R`. It takes values in `[0, pi / R]`
on all of `ℝ`, and is smooth at every positive `s`, where its derivative is
`1 / (s * (R^2 + (log s)^2))`.

The derivative follows from the ordinary log/arctan chain rule; the global
bounds follow from the strict range of arctan. No smoothness or continuity
at zero is asserted for the totalized real-log expression.

Source: Gu–Yau, `critical-points.pdf`, Propositions 2.3–2.4. This primitive
allows the actual weighted energy identity to use the profile
`1 / (R^2 + v^2)` when the energy is positive and `v` is its logarithm.
The module is purely scalar calculus and assumes no geometric or integral
identity.
-/

open scoped ContDiff

namespace CriticalPoint

/-- The bounded primitive used for the Lorentzian profile of logarithmic energy. -/
@[expose] public noncomputable def logLorentzianWeight (R s : ℝ) : ℝ :=
  (Real.arctan (Real.log s / R) + Real.pi / 2) / R

private theorem logLorentzianWeight_hasDerivAt {R s : ℝ} (hR : 0 < R) (hs : 0 < s) :
    HasDerivAt (logLorentzianWeight R)
      (1 / (s * (R ^ 2 + (Real.log s) ^ 2))) s := by
  have hlog := (Real.hasDerivAt_log hs.ne').div_const R
  have h := (((Real.hasDerivAt_arctan (Real.log s / R)).comp s hlog).add_const
    (Real.pi / 2)).div_const R
  change HasDerivAt (fun t : ℝ ↦ (Real.arctan (Real.log t / R) + Real.pi / 2) / R)
    (1 / (s * (R ^ 2 + (Real.log s) ^ 2))) s
  convert h using 1
  · rfl
  · have hden : 0 < 1 + (Real.log s / R) ^ 2 := by positivity
    have hdenR : 0 < R ^ 2 + (Real.log s) ^ 2 := by positivity
    field_simp [hR.ne', hs.ne', hden.ne', hdenR.ne']

/-- Global range bounds and the exact smooth calculus of the weight at positive
arguments. In particular, local smoothness is available at every positive
energy value without claiming global smoothness at zero. -/
public theorem logLorentzianWeight_properties {R : ℝ} (hR : 0 < R) :
    (∀ s : ℝ, 0 ≤ logLorentzianWeight R s ∧
      logLorentzianWeight R s ≤ Real.pi / R) ∧
    ∀ s : ℝ, 0 < s →
      ContDiffAt ℝ ∞ (logLorentzianWeight R) s ∧
      HasDerivAt (logLorentzianWeight R)
        (1 / (s * (R ^ 2 + (Real.log s) ^ 2))) s ∧
      deriv (logLorentzianWeight R) s = 1 / (s * (R ^ 2 + (Real.log s) ^ 2)) := by
  constructor
  · intro s
    change 0 ≤ (Real.arctan (Real.log s / R) + Real.pi / 2) / R ∧
      (Real.arctan (Real.log s / R) + Real.pi / 2) / R ≤ Real.pi / R
    constructor
    · apply (div_pos _ hR).le
      linarith [Real.neg_pi_div_two_lt_arctan (Real.log s / R)]
    · apply ((div_lt_div_iff_of_pos_right hR).2 ?_).le
      linarith [Real.arctan_lt_pi_div_two (Real.log s / R)]
  · intro s hs
    have hd := logLorentzianWeight_hasDerivAt hR hs
    refine ⟨?_, hd, hd.deriv⟩
    change ContDiffAt ℝ ∞
      (fun t : ℝ ↦ (Real.arctan (Real.log t / R) + Real.pi / 2) / R) s
    exact (((Real.contDiffAt_log.2 hs.ne').div_const R).arctan.add contDiffAt_const).div_const R

end CriticalPoint
