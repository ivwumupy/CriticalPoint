module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Tactic.Linarith

/-!
# Centered L1 convergence from ordered functions and convergent averages

If integrable functions lie above an integrable limit almost everywhere and
their actual averages converge to its average, their centered versions converge
in L1. The reversed centered difference has integral zero and is bounded above
by the scalar difference of the averages. The one-sided L1 estimate gives a
bound tending to zero, also when the finite measure is zero.
-/

public section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace CriticalPoint

/-- Almost-everywhere ordering and convergence of actual averages imply strong
L1 convergence after centering, for any finite measure. -/
theorem tendsto_centered_eLpNorm_one_of_ae_le_of_tendsto_average
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (f : ℕ → X → ℝ) (v : X → ℝ)
    (hf : ∀ n, Integrable (f n) μ) (hv : Integrable v μ)
    (hle : ∀ n, ∀ᵐ x ∂μ, v x ≤ f n x)
    (hmean : Tendsto (fun n ↦ ⨍ x, f n x ∂μ) atTop (𝓝 (⨍ x, v x ∂μ))) :
    Tendsto (fun n ↦ eLpNorm
      ((fun x ↦ f n x - ⨍ y, f n y ∂μ) - (fun x ↦ v x - ⨍ y, v y ∂μ)) 1 μ)
      atTop (𝓝 0) := by
  have hdiff : Tendsto (fun n ↦ ENNReal.ofReal
      ((⨍ x, f n x ∂μ) - ⨍ x, v x ∂μ)) atTop (𝓝 0) := by
    simpa only [sub_self, ENNReal.ofReal_zero, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (hmean.sub_const (⨍ x, v x ∂μ))
  have hmajor : Tendsto (fun n ↦ 2 * μ univ * ENNReal.ofReal
      ((⨍ x, f n x ∂μ) - ⨍ x, v x ∂μ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul
      (a := 2 * μ univ) hdiff (Or.inr (by finiteness))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmajor
    (fun _ ↦ bot_le)
  intro n
  dsimp only
  rw [eLpNorm_sub_comm]
  apply eLpNorm_one_le_of_le'
    ((hv.sub (integrable_const _)).sub ((hf n).sub (integrable_const _)))
  · simp only [Pi.sub_apply]
    rw [integral_sub (f := fun x ↦ v x - ⨍ y, v y ∂μ)
      (g := fun x ↦ f n x - ⨍ y, f n y ∂μ) (hv.sub (integrable_const _))
      ((hf n).sub (integrable_const _)), integral_sub_average, integral_sub_average]
    simp
  · filter_upwards [hle n] with x hx
    simp only [Pi.sub_apply]
    linarith

end CriticalPoint
