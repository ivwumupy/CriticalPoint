module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.Push

/-!
# From sequences to uniform spectral thresholds

For any family with real spectral parameters, eventual satisfaction of a
property is equivalent to absence of a sequence of counterexamples whose
parameters tend to positive infinity. The reverse implication chooses the nth
counterexample with parameter at least n.

This is the order-theoretic reduction in the paragraph preceding Theorem 1.2
of Gu–Yau, `critical-points.pdf`, p. 2. It does not assert the geometric rigidity
or genericity results required for that theorem.
-/

public section

open Filter

namespace CriticalPoint

/-- Failure of an eventual spectral bound is witnessed by a sequence
whose real spectral parameters tend to positive infinity. -/
theorem threshold_iff_no_bad_sequence {α : Type*}
    (value : α → ℝ) (good : α → Prop) :
    (∃ L : ℝ, ∀ a, L ≤ value a → good a) ↔
      ¬ ∃ a : ℕ → α, Tendsto (fun n ↦ value (a n)) atTop atTop ∧
        ∀ n, ¬ good (a n) := by
  constructor
  · rintro ⟨L, hL⟩ ⟨a, ha, hbad⟩
    obtain ⟨n, hn⟩ := (ha.eventually (eventually_ge_atTop L)).exists
    exact hbad n (hL (a n) hn)
  · intro h
    by_contra hbound
    push Not at hbound
    choose a ha hbad using fun n : ℕ ↦ hbound (n : ℝ)
    apply h
    refine ⟨a, ?_, hbad⟩
    exact tendsto_atTop_mono ha tendsto_natCast_atTop_atTop

end CriticalPoint
