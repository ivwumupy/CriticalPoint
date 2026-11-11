module

public import CriticalPoint.Analysis.AELimitIntegrableL1
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Integrable limits of centered regularized logarithms

For bounded nonnegative measurable energy, a uniform centered L¹ bound and a
positive-measure set where the energy is bounded below control the means of
`log (E + ε)`. Fatou's lemma then yields integrability of `log E`; dominated
convergence identifies the limit of the means.
-/

open MeasureTheory Filter Set
open scoped Topology

public section

namespace CriticalPoint

private lemma abs_le_abs_add_of_mem_Icc {l x u : ℝ} (hl : l ≤ x) (hu : x ≤ u) :
    |x| ≤ |l| + |u| := by
  rw [abs_le]
  constructor
  · have := neg_abs_le l
    have := abs_nonneg u
    linarith
  · have := le_abs_self u
    have := abs_nonneg l
    linarith

private theorem integral_abs_le_of_centered_anchor {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {f : X → ℝ} (hf : Integrable f μ)
    {S : Set X} (hS : MeasurableSet S) (hSpos : 0 < μ.real S)
    {a U C : ℝ} (hanchor : ∀ x ∈ S, a ≤ f x) (hupper : ∀ x, f x ≤ U)
    (hcenter : (∫ x, |f x - ⨍ y, f y ∂μ| ∂μ) ≤ C) :
    (∫ x, |f x| ∂μ) ≤
      C + μ.real univ * (|a - C / μ.real S| + |U|) := by
  let m := ⨍ x, f x ∂μ
  have hμ : μ ≠ 0 := by
    intro h
    simp [h, Measure.real] at hSpos
  have hmupper : m ≤ U := by
    obtain ⟨x, hx⟩ := exists_average_le hμ hf
    exact hx.trans (hupper x)
  have hicenter : Integrable (fun x => |f x - m|) μ :=
    (hf.sub (integrable_const m)).abs
  have hanchorint : μ.real S * (a - m) ≤ C := by
    calc
      μ.real S * (a - m) = ∫ _ in S, a - m ∂μ := by
        simp [integral_const, Measure.real, smul_eq_mul]
      _ ≤ ∫ x in S, |f x - m| ∂μ := by
        apply integral_mono_ae (integrable_const _) hicenter.integrableOn
        filter_upwards [ae_restrict_mem hS] with x hx
        exact (sub_le_sub_right (hanchor x hx) m).trans (le_abs_self _)
      _ ≤ ∫ x, |f x - m| ∂μ :=
        setIntegral_le_integral hicenter (ae_of_all _ (fun _ => abs_nonneg _))
      _ ≤ C := hcenter
  have hmlower : a - C / μ.real S ≤ m := by
    have hdiv : a - m ≤ C / μ.real S :=
      (le_div_iff₀ hSpos).2 (by nlinarith [hanchorint])
    linarith
  have hmabs : |m| ≤ |a - C / μ.real S| + |U| :=
    abs_le_abs_add_of_mem_Icc hmlower hmupper
  calc
    (∫ x, |f x| ∂μ) ≤ ∫ x, |f x - m| + |m| ∂μ := by
      apply integral_mono hf.abs (hicenter.add (integrable_const _))
      intro x
      calc
        |f x| = |(f x - m) + m| := by rw [sub_add_cancel]
        _ ≤ |f x - m| + |m| := abs_add_le _ _
    _ = (∫ x, |f x - m| ∂μ) + μ.real univ * |m| := by
      rw [integral_add hicenter (integrable_const _), integral_const, smul_eq_mul]
    _ ≤ C + μ.real univ * (|a - C / μ.real S| + |U|) :=
      add_le_add hcenter (mul_le_mul_of_nonneg_left hmabs (ENNReal.toReal_nonneg))

private theorem integrable_log_add_regularization {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {E : X → ℝ} (hE : Measurable E)
    (hEnonneg : ∀ x, 0 ≤ E x) {B ε : ℝ} (hEbound : ∀ x, E x ≤ B)
    (hεpos : 0 < ε) (hεle : ε ≤ 1) :
    Integrable (fun x => Real.log (E x + ε)) μ := by
  apply (integrable_const (|Real.log ε| + |Real.log (B + 1)|)).mono'
    ((hE.add measurable_const).log.aestronglyMeasurable)
  filter_upwards [] with x
  change |Real.log (E x + ε)| ≤ |Real.log ε| + |Real.log (B + 1)|
  exact abs_le_abs_add_of_mem_Icc
    (Real.log_le_log hεpos (by linarith [hEnonneg x]))
    (Real.log_le_log (by linarith [hEnonneg x]) (by linarith [hEbound x]))

private theorem tendsto_average_log_add_regularization {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {E : X → ℝ} (hE : Measurable E)
    (hEpos : ∀ᵐ x ∂μ, 0 < E x) {B : ℝ} (hEbound : ∀ x, E x ≤ B)
    {ε : ℕ → ℝ} (hεpos : ∀ n, 0 < ε n) (hεle : ∀ n, ε n ≤ 1)
    (hεlim : Tendsto ε atTop (𝓝 0))
    (hint : Integrable (fun x => Real.log (E x)) μ) :
    Tendsto (fun n => ⨍ x, Real.log (E x + ε n) ∂μ) atTop
      (𝓝 (⨍ x, Real.log (E x) ∂μ)) := by
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n => Real.log (E x + ε n)) atTop
      (𝓝 (Real.log (E x))) := by
    filter_upwards [hEpos] with x hx
    have hsum : Tendsto (fun n => E x + ε n) atTop (𝓝 (E x)) := by
      simpa using (tendsto_const_nhds (x := E x)).add hεlim
    exact hsum.log hx.ne'
  have hibound : Integrable (fun x => |Real.log (E x)| + |Real.log (B + 1)|) μ :=
    hint.abs.add (integrable_const _)
  have hbound (n : ℕ) : ∀ᵐ x ∂μ,
      ‖Real.log (E x + ε n)‖ ≤ |Real.log (E x)| + |Real.log (B + 1)| := by
    filter_upwards [hEpos] with x hx
    rw [Real.norm_eq_abs]
    exact abs_le_abs_add_of_mem_Icc
      (Real.log_le_log hx (by linarith [hεpos n]))
      (Real.log_le_log (by linarith [hεpos n]) (by linarith [hEbound x, hεle n]))
  have hintlim := tendsto_integral_of_dominated_convergence _
    (fun n => (hE.add measurable_const).log.aestronglyMeasurable) hibound hbound hlim
  simpa only [average_eq, smul_eq_mul, Pi.add_apply] using
    tendsto_const_nhds.mul hintlim

/-- A uniform centered L¹ bound for regularized logarithms yields integrability of
`log E` and convergence of the regularized means. The positive-measure anchor
prevents the means from escaping to minus infinity. -/
theorem integrable_log_of_uniform_centered_regularizations
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {E : X → ℝ} (hE : Measurable E) (hEnonneg : ∀ x, 0 ≤ E x)
    (hEpos : ∀ᵐ x ∂μ, 0 < E x) {B : ℝ} (hEbound : ∀ x, E x ≤ B)
    {S : Set X} (hS : MeasurableSet S) (hSpos : 0 < μ.real S)
    {a : ℝ} (ha : 0 < a) (hanchor : ∀ x ∈ S, a ≤ E x)
    {ε : ℕ → ℝ} (hεpos : ∀ n, 0 < ε n) (hεle : ∀ n, ε n ≤ 1)
    (hεlim : Tendsto ε atTop (𝓝 0)) {C : ℝ}
    (hcenter : ∀ n, (∫ x, |Real.log (E x + ε n) -
      ⨍ y, Real.log (E y + ε n) ∂μ| ∂μ) ≤ C) :
    Integrable (fun x => Real.log (E x)) μ ∧
      Tendsto (fun n => ⨍ x, Real.log (E x + ε n) ∂μ) atTop
        (𝓝 (⨍ x, Real.log (E x) ∂μ)) := by
  have hf (n : ℕ) : Integrable (fun x => Real.log (E x + ε n)) μ :=
    integrable_log_add_regularization μ hE hEnonneg hEbound (hεpos n) (hεle n)
  have hbound (n : ℕ) : (∫ x, ‖Real.log (E x + ε n)‖ ∂μ) ≤
      C + μ.real univ * (|Real.log a - C / μ.real S| + |Real.log (B + 1)|) := by
    simpa only [Real.norm_eq_abs] using
      integral_abs_le_of_centered_anchor μ (hf n) hS hSpos
        (fun x hx => Real.log_le_log ha (by linarith [hanchor x hx, hεpos n]))
        (fun x => Real.log_le_log (by linarith [hEnonneg x, hεpos n])
          (by linarith [hEbound x, hεle n])) (hcenter n)
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n => Real.log (E x + ε n)) atTop
      (𝓝 (Real.log (E x))) := by
    filter_upwards [hEpos] with x hx
    have hsum : Tendsto (fun n => E x + ε n) atTop (𝓝 (E x)) := by
      simpa using (tendsto_const_nhds (x := E x)).add hεlim
    exact hsum.log hx.ne'
  have hint := (integrable_of_ae_tendsto_uniform_integral_norm_bound hf hbound hlim
    hE.log.aestronglyMeasurable).1
  exact ⟨hint,
    tendsto_average_log_add_regularization μ hE hEpos hEbound hεpos hεle hεlim hint⟩

end CriticalPoint
