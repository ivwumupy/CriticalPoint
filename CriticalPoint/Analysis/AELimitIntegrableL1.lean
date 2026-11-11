module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# L¹ Fatou transfer

An almost everywhere limit with uniform integral norm bounds is integrable.
This uses Fatou for the pointwise norms, with explicit measurability.
-/

open Filter MeasureTheory
open scoped ENNReal Topology

public section

namespace CriticalPoint

/-- An almost-everywhere limit of functions with uniformly bounded `L¹` norms is
integrable, and its `L¹` norm obeys the same bound. -/
theorem integrable_of_ae_tendsto_uniform_integral_norm_bound
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {f : ℕ → α → E} {F : α → E} {C : ℝ}
    (hf : ∀ n, Integrable (f n) μ)
    (hbound : ∀ n, ∫ x, ‖f n x‖ ∂μ ≤ C)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (F x)))
    (hF : AEStronglyMeasurable F μ) :
    Integrable F μ ∧ ∫ x, ‖F x‖ ∂μ ≤ C := by
  have hC : 0 ≤ C := (integral_nonneg fun _ => norm_nonneg _).trans (hbound 0)
  have hbound' (n : ℕ) : ∫⁻ x, ‖f n x‖ₑ ∂μ ≤ ENNReal.ofReal C := by
    rw [← ofReal_integral_norm_eq_lintegral_enorm (hf n)]
    exact ENNReal.ofReal_le_ofReal (hbound n)
  have hFatou : ∫⁻ x, ‖F x‖ₑ ∂μ ≤ ENNReal.ofReal C := calc
    ∫⁻ x, ‖F x‖ₑ ∂μ = ∫⁻ x, liminf (fun n => ‖f n x‖ₑ) atTop ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hlim] with x hx
      exact hx.enorm.liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ x, ‖f n x‖ₑ ∂μ) atTop :=
      lintegral_liminf_le' fun n => (hf n).aestronglyMeasurable.enorm
    _ ≤ ENNReal.ofReal C :=
      liminf_le_of_frequently_le (Filter.Eventually.of_forall hbound').frequently
  have hFi : Integrable F μ :=
    ⟨hF, hasFiniteIntegral_iff_enorm.mpr (hFatou.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hFi, (ENNReal.ofReal_le_ofReal_iff hC).mp ?_⟩
  rw [ofReal_integral_norm_eq_lintegral_enorm hFi]
  exact hFatou

end CriticalPoint
