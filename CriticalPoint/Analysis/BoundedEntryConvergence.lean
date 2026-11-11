module

public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic

/-! Strong convergence of the bounded entries of the gradient projections in Proposition 4.3. -/

public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace CriticalPoint

/-- On a disk of finite measure, a uniformly bounded difference whose squared norm
has vanishing integral converges strongly in every finite Lᵖ, for p ≥ 1. -/
theorem tendsto_eLpNorm_of_bounded_integral_sq {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} [IsFiniteMeasure μ] {f : ℕ → α → E}
    (hm : ∀ n, AEStronglyMeasurable (f n) μ) {B : ℝ} (hb : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ B)
    (hlim : Tendsto (fun n ↦ ∫ x, ‖f n x‖^2 ∂μ) atTop (𝓝 0))
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤) :
    Tendsto (fun n ↦ eLpNorm (f n) p μ) atTop (𝓝 0) := by
  have hL2 : Tendsto (fun n ↦ eLpNorm (f n) 2 μ) atTop (𝓝 0) := by
    have h := (ENNReal.continuous_ofReal.tendsto (Real.sqrt 0)).comp
      ((Real.continuous_sqrt.tendsto 0).comp hlim)
    simp only [Real.sqrt_zero, ENNReal.ofReal_zero] at h
    apply h.congr
    intro n
    have hf : MemLp (f n) 2 μ := MemLp.of_bound (hm n) B (hb n)
    rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    simp [Real.sqrt_eq_rpow, one_div, Function.comp_def]
  have hmeasure : TendstoInMeasure μ f atTop (0 : α → E) := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
    simpa using hL2
  have hui : UnifIntegrable f p μ := by
    apply unifIntegrable_of hp hpt hm
    intro ε hε
    let C : ℝ≥0 := ⟨max B 0 + 1, by positivity⟩
    refine ⟨C, fun n ↦ ?_⟩
    have hz : {x | C ≤ ‖f n x‖₊}.indicator (f n) =ᵐ[μ] 0 := by
      filter_upwards [hb n] with x hx
      rw [indicator_of_notMem]
      · rfl
      · change ¬ max B 0 + 1 ≤ ‖f n x‖
        linarith [le_max_left B 0]
    simp [eLpNorm_congr_ae hz]
  simpa using tendsto_Lp_finite_of_tendstoInMeasure hp hpt hm (MemLp.zero) hui hmeasure

end CriticalPoint
