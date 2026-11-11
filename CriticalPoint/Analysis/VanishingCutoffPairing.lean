module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Positivity

/-!
# Transfer of shrinking cutoff bounds through a bounded approximation

A uniformly bounded sequence of measurable weights converges almost everywhere.
If its pairings against an integrable kernel are bounded by a shrinking cutoff
of one fixed integrable function, the limiting weight has vanishing pairings.
The approximation limit is taken at each fixed cutoff radius first.
-/

public section

open Filter MeasureTheory
open scoped Topology

namespace CriticalPoint

/-- Transfer an integral bound from uniformly bounded approximations to their
almost everywhere limit, for one fixed integrable pairing kernel. -/
theorem abs_integral_mul_le_of_bounded_approximation
    {α I : Type*} [MeasurableSpace α] (μ : Measure α)
    (li : Filter I) [li.IsCountablyGenerated] [li.NeBot]
    (w : I → α → ℝ) (v k : α → ℝ) (A C : ℝ)
    (hwmeas : ∀ᶠ i in li, AEStronglyMeasurable (w i) μ)
    (hwbound : ∀ᶠ i in li, ∀ᵐ x ∂μ, |w i x| ≤ A)
    (hwlim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ w i x) li (𝓝 (v x)))
    (hk : Integrable k μ)
    (hbound : ∀ᶠ i in li, |∫ x, w i x * k x ∂μ| ≤ C) :
    |∫ x, v x * k x ∂μ| ≤ C := by
  have hlim : Tendsto (fun i ↦ ∫ x, w i x * k x ∂μ) li
      (𝓝 (∫ x, v x * k x ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x ↦ A * ‖k x‖)
    · filter_upwards [hwmeas] with i hi
      exact hi.mul hk.aestronglyMeasurable
    · filter_upwards [hwbound] with i hi
      filter_upwards [hi] with x hx
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    · exact hk.norm.const_mul A
    · filter_upwards [hwlim] with x hx
      exact hx.mul_const (k x)
  exact le_of_tendsto hlim.abs hbound

/-- If all approximating weights satisfy a common local divergence bound,
their limit has zero cutoff pairing as the cutoff tends to zero almost
everywhere. No bound on the singular field itself is used. -/
theorem tendsto_cutoff_pairing_zero_of_approximation
    {α R I : Type*} [MeasurableSpace α] (μ : Measure α)
    (l : Filter R) [l.IsCountablyGenerated]
    (li : Filter I) [li.IsCountablyGenerated] [li.NeBot]
    (χ k : R → α → ℝ) (w : I → α → ℝ) (v b : α → ℝ) (A : ℝ)
    (hwmeas : ∀ᶠ i in li, AEStronglyMeasurable (w i) μ)
    (hwbound : ∀ᶠ i in li, ∀ᵐ x ∂μ, |w i x| ≤ A)
    (hwlim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ w i x) li (𝓝 (v x)))
    (hb : Integrable b μ)
    (hχmeas : ∀ᶠ r in l, AEStronglyMeasurable (χ r) μ)
    (hχbound : ∀ᶠ r in l, ∀ᵐ x ∂μ, |χ r x| ≤ 1)
    (hχlim : ∀ᵐ x ∂μ, Tendsto (fun r ↦ χ r x) l (𝓝 0))
    (hk : ∀ᶠ r in l, Integrable (k r) μ)
    (hbound : ∀ᶠ r in l, ∀ᶠ i in li,
      |∫ x, w i x * k r x ∂μ| ≤ ∫ x, |χ r x| * b x ∂μ) :
    Tendsto (fun r ↦ ∫ x, v x * k r x ∂μ) l (𝓝 0) := by
  have hlim : Tendsto (fun r ↦ ∫ x, |χ r x| * b x ∂μ) l (𝓝 0) := by
    have hzero : (∫ _ : α, (0 : ℝ) ∂μ) = 0 := integral_zero α ℝ
    rw [← hzero]
    apply tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖b x‖)
    · filter_upwards [hχmeas] with r hr
      exact hr.norm.mul hb.aestronglyMeasurable
    · filter_upwards [hχbound] with r hr
      filter_upwards [hr] with x hx
      simpa only [norm_mul, Real.norm_eq_abs, abs_abs, one_mul] using
        mul_le_mul_of_nonneg_right hx (abs_nonneg (b x))
    · exact hb.norm
    · filter_upwards [hχlim] with x hx
      simpa using hx.abs.mul_const (b x)
  apply squeeze_zero_norm' _ hlim
  filter_upwards [hk, hbound] with r hr hbr
  simpa only [Real.norm_eq_abs] using abs_integral_mul_le_of_bounded_approximation
    μ li w v (k r) A (∫ x, |χ r x| * b x ∂μ) hwmeas hwbound hwlim hr hbr

end CriticalPoint
