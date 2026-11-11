module

public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# L² pairings with shrinking support

A fixed L² function has vanishing L² mass on measurable sets that eventually
avoid almost every point. Consequently its integral pairing with uniformly
L²-bounded functions supported on those sets tends to zero. The measure is
arbitrary; neither finite total measure nor a bound on the measures of the
shrinking sets is required.

This is the cutoff-error estimate for removing finite singular sets from weak
first-order identities on surfaces. Dominated convergence is applied to the
square of the fixed function, and Hölder's inequality bounds the pairing.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace CriticalPoint

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The L² norm of a fixed function restricted to sets that eventually avoid almost
every point tends to zero. No finite measure assumption is needed. -/
theorem tendsto_eLpNorm_indicator_of_ae_eventually_notMem
    {F : X → ℝ} (hF : MemLp F 2 μ) {s : ℕ → Set X}
    (hs : ∀ n, MeasurableSet (s n))
    (hvanish : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∉ s n) :
    Tendsto (fun n => eLpNorm ((s n).indicator F) 2 μ) atTop (𝓝 0) := by
  have hlocal (n : ℕ) : MemLp ((s n).indicator F) 2 μ :=
    hF.indicator (hs n).nullMeasurableSet
  have hsq : Tendsto (fun n => ∫ x, ((s n).indicator F x) ^ 2 ∂μ)
      atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (fun x => (F x) ^ 2)
      (fun n => (hlocal n).integrable_sq.aestronglyMeasurable) hF.integrable_sq
      (fun n => ae_of_all _ (fun x => by
        by_cases hx : x ∈ s n
        · simp [Set.indicator_of_mem hx, Real.norm_eq_abs]
        · simp [Set.indicator_of_notMem hx, sq_nonneg]))
      (f := fun _ => (0 : ℝ)) (by
        filter_upwards [hvanish] with x hx
        apply tendsto_const_nhds.congr'
        filter_upwards [hx] with n hn
        simp [Set.indicator_of_notMem hn])
    simpa using h
  have hrepr (n : ℕ) : eLpNorm ((s n).indicator F) 2 μ =
      ENNReal.ofReal (Real.sqrt (∫ x, ((s n).indicator F x) ^ 2 ∂μ)) := by
    rw [MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num) (hlocal n)]
    simp [Real.sqrt_eq_rpow, Real.norm_eq_abs, sq_abs, one_div]
  simp_rw [hrepr]
  simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (Real.continuous_sqrt.continuousAt.tendsto.comp hsq)

/-- Pairing a fixed L² function with uniformly L²-bounded functions supported on
shrinking measurable sets tends to zero. -/
theorem tendsto_integral_mul_of_l2_shrinking_support
    {F : X → ℝ} (hF : MemLp F 2 μ) {g : ℕ → X → ℝ}
    (hg : ∀ n, MemLp (g n) 2 μ) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hbound : ∀ n, eLpNorm (g n) 2 μ ≤ C) {s : ℕ → Set X}
    (hs : ∀ n, MeasurableSet (s n))
    (hsupp : ∀ n x, x ∉ s n → g n x = 0)
    (hvanish : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∉ s n) :
    Tendsto (fun n => ∫ x, F x * g n x ∂μ) atTop (𝓝 0) := by
  have hlocal (n : ℕ) : MemLp ((s n).indicator F) 2 μ :=
    hF.indicator (hs n).nullMeasurableSet
  have hzero := tendsto_eLpNorm_indicator_of_ae_eventually_notMem hF hs hvanish
  have hmajor : Tendsto (fun n => eLpNorm ((s n).indicator F) 2 μ * C)
      atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const hzero (Or.inr hC)
  rw [tendsto_zero_iff_enorm_tendsto_zero, ENNReal.tendsto_nhds_zero]
  intro ε hε
  filter_upwards [ENNReal.tendsto_nhds_zero.mp hmajor ε hε] with n hn
  refine le_trans ?_ hn
  have heq : (fun x => F x * g n x) = (s n).indicator F • g n := by
    funext x
    by_cases hx : x ∈ s n
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx, hsupp n x hx]
  rw [heq]
  calc
    ‖∫ x, ((s n).indicator F • g n) x ∂μ‖ₑ
      ≤ ∫⁻ x, ‖((s n).indicator F • g n) x‖ₑ ∂μ :=
        enorm_integral_le_lintegral_enorm _
    _ = eLpNorm ((s n).indicator F • g n) 1 μ :=
      (eLpNorm_one_eq_lintegral_enorm
        ((hlocal n).aestronglyMeasurable.smul (hg n).aestronglyMeasurable)).symm
    _ ≤ eLpNorm ((s n).indicator F) 2 μ * eLpNorm (g n) 2 μ :=
      eLpNorm_smul_le_mul_eLpNorm (hlocal n).aestronglyMeasurable
        (hg n).aestronglyMeasurable
    _ ≤ eLpNorm ((s n).indicator F) 2 μ * C := by
      gcongr
      exact hbound n

end CriticalPoint
