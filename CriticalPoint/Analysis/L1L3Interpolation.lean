module

public import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic.NormNum

/-!
# Fixed-exponent L1/L12 compactness upgrade

For an arbitrary measure, a sequence of real functions with a common finite
L12 seminorm bound and an actual L1 limit has that same L12 bound at its limit,
and its errors converge to zero in L3. The limit is genuinely in L12. The bound
may be zero; the measure need not be finite. No a.e. subsequence, L12 limit, or
L3 convergence is supplied as a premise.

Actual L1 convergence gives convergence in measure and then one a.e.-convergent
subsequence. Native Fatou semicontinuity preserves the common bound. Hölder
applied to the two norm powers with exponents `11/3` and `33/2` gives
`‖f‖₃ ≤ ‖f‖₁^(3/11) ‖f‖₁₂^(8/11)`. The triangle inequality bounds the L12
error by `C+C`; this is finite, including when C is zero. Continuity of positive
ENNReal powers and multiplication by that finite constant, followed by order
squeezing, proves the L3 limit. No sequence seminorm is converted to a real
number. Real conversion is used only to verify finite rational exponent
identities, with both finiteness obligations proved.

Source role: Gu–Yau, `critical-points.pdf`, Propositions 2.4, 4.1, and 4.5.
The strong L3 convergence used in Proposition 4.5 follows from an actual L1
limit and the q=12 uniform bound of Proposition 2.4 by this fixed-exponent
upgrade. This does not formalize Proposition 4.1's all-exponent subsequence
extraction, prove Rellich compactness, or supply the original sequence estimates.
On an infinite measure space early sequence terms need not be L1 or L3; the
conclusion correctly concerns the seminorm limit, without imposing L3 membership
on every early sequence term.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace CriticalPoint

private theorem l1l3_interpolation_bound
    {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : α → ℝ)
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 3 μ ≤ eLpNorm f 1 μ ^ (3 / 11 : ℝ) *
      eLpNorm f 12 μ ^ (8 / 11 : ℝ) := by
  let : ENNReal.HolderTriple (11 / 3 : ℝ≥0∞) (33 / 2) 3 := by
    apply ENNReal.HolderTriple.of_toReal
    constructor <;> norm_num
  have hprod : (fun x ↦ ‖f x‖ₑ ^ (3 / 11 : ℝ)) *
      (fun x ↦ ‖f x‖ₑ ^ (8 / 11 : ℝ)) = (fun x ↦ ‖f x‖ₑ) := by
    funext x
    change ‖f x‖ₑ ^ (3 / 11 : ℝ) * ‖f x‖ₑ ^ (8 / 11 : ℝ) = ‖f x‖ₑ
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)]
    norm_num
  have h := eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal
    (p := (11 / 3 : ℝ≥0∞)) (q := (33 / 2 : ℝ≥0∞)) (r := (3 : ℝ≥0∞))
    ((hf.enorm.pow_const (3 / 11 : ℝ)).aestronglyMeasurable)
    ((hf.enorm.pow_const (8 / 11 : ℝ)).aestronglyMeasurable)
  rw [hprod, eLpNorm_enorm f hf,
    eLpNorm_enorm_rpow f hf (by norm_num : (0 : ℝ) < 3 / 11),
    eLpNorm_enorm_rpow f hf (by norm_num : (0 : ℝ) < 8 / 11)] at h
  have h₁ : (11 / 3 : ℝ≥0∞) * (3 / 11) = 1 := by
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    norm_num
  have h₁₂ : (33 / 2 : ℝ≥0∞) * (8 / 11) = 12 := by
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    norm_num
  norm_num [ENNReal.ofReal_div_of_pos] at h
  rwa [h₁, h₁₂] at h

private theorem l1l3_limit_bound
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {wSeq : ℕ → α → ℝ} {w : α → ℝ} {C : ℝ≥0∞}
    (hw : MemLp w 1 μ) (hseq : ∀ n, MemLp (wSeq n) 12 μ)
    (hbound : ∀ n, eLpNorm (wSeq n) 12 μ ≤ C)
    (hconv : Tendsto (fun n ↦ eLpNorm (wSeq n - w) 1 μ) atTop (𝓝 0)) :
    eLpNorm w 12 μ ≤ C := by
  obtain ⟨ns, _, hns⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (1 : ℝ≥0∞) ≠ 0) hconv).exists_seq_tendsto_ae
  exact Lp.eLpNorm_le_of_ae_tendsto (Filter.Eventually.of_forall fun n ↦ hbound (ns n))
    (fun n ↦ (hseq (ns n)).aestronglyMeasurable) hw.aestronglyMeasurable hns

/-- An actual L1 limit inherits a common finite L12 bound, and the original errors
converge in L3, for an arbitrary measure and including a zero common bound. -/
theorem memLp_twelve_and_tendsto_three_of_tendsto_one
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {wSeq : ℕ → α → ℝ} {w : α → ℝ} {C : ℝ≥0∞}
    (hw : MemLp w 1 μ) (hseq : ∀ n, MemLp (wSeq n) 12 μ) (hC : C < ∞)
    (hbound : ∀ n, eLpNorm (wSeq n) 12 μ ≤ C)
    (hconv : Tendsto (fun n ↦ eLpNorm (wSeq n - w) 1 μ) atTop (𝓝 0)) :
    MemLp w 12 μ ∧ eLpNorm w 12 μ ≤ C ∧
      Tendsto (fun n ↦ eLpNorm (wSeq n - w) 3 μ) atTop (𝓝 0) := by
  have hwC := l1l3_limit_bound hw hseq hbound hconv
  have hdiff (n : ℕ) : eLpNorm (wSeq n - w) 12 μ ≤ C + C :=
    (eLpNorm_sub_le (by norm_num)).trans (add_le_add (hbound n) hwC)
  have hpow : Tendsto (fun n ↦ eLpNorm (wSeq n - w) 1 μ ^ (3 / 11 : ℝ))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def,
      ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 3 / 11)] using
      (ENNReal.continuous_rpow_const (y := (3 / 11 : ℝ))).tendsto 0 |>.comp hconv
  have hfinite : (C + C) ^ (8 / 11 : ℝ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.add_ne_top.mpr ⟨hC.ne, hC.ne⟩)
  have hmajorant : Tendsto
      (fun n ↦ eLpNorm (wSeq n - w) 1 μ ^ (3 / 11 : ℝ) *
        (C + C) ^ (8 / 11 : ℝ)) atTop (𝓝 0) := by
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const hpow (Or.inr hfinite)
  refine ⟨hwC.trans_lt hC, hwC, ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmajorant
    (fun _ ↦ bot_le) (fun n ↦ ?_)
  exact (l1l3_interpolation_bound (wSeq n - w)
    ((hseq n).aestronglyMeasurable.sub hw.aestronglyMeasurable)).trans
      (mul_le_mul_right (ENNReal.rpow_le_rpow (hdiff n) (by norm_num)) _)

end CriticalPoint
