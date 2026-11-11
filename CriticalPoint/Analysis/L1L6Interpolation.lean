module

public import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic.NormNum

/-! Fixed-exponent L1/L6 compactness upgrade to strong L3 convergence. -/

public section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace CriticalPoint

private theorem l1l6_interpolation_bound
    {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : α → ℝ)
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 3 μ ≤ eLpNorm f 1 μ ^ (1 / 5 : ℝ) *
      eLpNorm f 6 μ ^ (4 / 5 : ℝ) := by
  let : ENNReal.HolderTriple (5 : ℝ≥0∞) (15 / 2) 3 := by
    apply ENNReal.HolderTriple.of_toReal
    constructor <;> norm_num
  have hprod : (fun x ↦ ‖f x‖ₑ ^ (1 / 5 : ℝ)) *
      (fun x ↦ ‖f x‖ₑ ^ (4 / 5 : ℝ)) = (fun x ↦ ‖f x‖ₑ) := by
    funext x
    change ‖f x‖ₑ ^ (1 / 5 : ℝ) * ‖f x‖ₑ ^ (4 / 5 : ℝ) = ‖f x‖ₑ
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)]
    norm_num
  have h := eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal
    (p := (5 : ℝ≥0∞)) (q := (15 / 2)) (r := (3 : ℝ≥0∞))
    ((hf.enorm.pow_const (1 / 5 : ℝ)).aestronglyMeasurable)
    ((hf.enorm.pow_const (4 / 5 : ℝ)).aestronglyMeasurable)
  rw [hprod, eLpNorm_enorm f hf,
    eLpNorm_enorm_rpow f hf (by norm_num : (0 : ℝ) < 1 / 5),
    eLpNorm_enorm_rpow f hf (by norm_num : (0 : ℝ) < 4 / 5)] at h
  have h₁ : (5 : ℝ≥0∞) * (1 / 5) = 1 := by
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    norm_num
  have h₆ : (15 / 2 : ℝ≥0∞) * (4 / 5) = 6 := by
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    norm_num
  norm_num [ENNReal.ofReal_div_of_pos] at h
  simp only [one_div] at h₁
  rwa [h₁, h₆] at h

private theorem l1l6_limit_bound
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {wSeq : ℕ → α → ℝ} {w : α → ℝ} {C : ℝ≥0∞}
    (hw : MemLp w 1 μ) (hseq : ∀ n, MemLp (wSeq n) 6 μ)
    (hbound : ∀ n, eLpNorm (wSeq n) 6 μ ≤ C)
    (hconv : Tendsto (fun n ↦ eLpNorm (wSeq n - w) 1 μ) atTop (𝓝 0)) :
    eLpNorm w 6 μ ≤ C := by
  obtain ⟨ns, _, hns⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (1 : ℝ≥0∞) ≠ 0) hconv).exists_seq_tendsto_ae
  exact Lp.eLpNorm_le_of_ae_tendsto (Filter.Eventually.of_forall fun n ↦ hbound (ns n))
    (fun n ↦ (hseq (ns n)).aestronglyMeasurable) hw.aestronglyMeasurable hns

/-- An actual L1 limit inherits a common finite L6 bound, and the original errors
converge in L3. -/
theorem memLp_six_and_tendsto_three_of_tendsto_one
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {wSeq : ℕ → α → ℝ} {w : α → ℝ} {C : ℝ≥0∞}
    (hw : MemLp w 1 μ) (hseq : ∀ n, MemLp (wSeq n) 6 μ) (hC : C < ∞)
    (hbound : ∀ n, eLpNorm (wSeq n) 6 μ ≤ C)
    (hconv : Tendsto (fun n ↦ eLpNorm (wSeq n - w) 1 μ) atTop (𝓝 0)) :
    MemLp w 6 μ ∧ eLpNorm w 6 μ ≤ C ∧
      Tendsto (fun n ↦ eLpNorm (wSeq n - w) 3 μ) atTop (𝓝 0) := by
  have hwC := l1l6_limit_bound hw hseq hbound hconv
  have hdiff (n : ℕ) : eLpNorm (wSeq n - w) 6 μ ≤ C + C :=
    (eLpNorm_sub_le (by norm_num)).trans (add_le_add (hbound n) hwC)
  have hpow : Tendsto (fun n ↦ eLpNorm (wSeq n - w) 1 μ ^ (1 / 5 : ℝ))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def,
      ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 5)] using
      (ENNReal.continuous_rpow_const (y := (1 / 5 : ℝ))).tendsto 0 |>.comp hconv
  have hfinite : (C + C) ^ (4 / 5 : ℝ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.add_ne_top.mpr ⟨hC.ne, hC.ne⟩)
  have hmajorant : Tendsto
      (fun n ↦ eLpNorm (wSeq n - w) 1 μ ^ (1 / 5 : ℝ) *
        (C + C) ^ (4 / 5 : ℝ)) atTop (𝓝 0) := by
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const hpow (Or.inr hfinite)
  refine ⟨hwC.trans_lt hC, hwC, ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmajorant
    (fun _ ↦ bot_le) (fun n ↦ ?_)
  exact (l1l6_interpolation_bound (wSeq n - w)
    ((hseq n).aestronglyMeasurable.sub hw.aestronglyMeasurable)).trans
      (mul_le_mul_right (ENNReal.rpow_le_rpow (hdiff n) (by norm_num)) _)

end CriticalPoint
