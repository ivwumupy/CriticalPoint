module

public import CriticalPoint.Analysis.DilationLocalBounds
public import CriticalPoint.Analysis.AELimitIntegrableL1
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! Passing the local first-moment estimates to the singular logarithm in §6.2. -/

public section
open MeasureTheory Metric Set Filter
open scoped Topology ContDiff
namespace CriticalPoint

/-- On a fixed disk, Fatou transfers the gradient bound to the singular energy
logarithm. Its integrable gradient then dominates the regularized gradients. -/
theorem singular_log_gradient_L1 {E : Plane → ℝ} (hE : ContDiff ℝ ∞ E)
    (h0 : ∀ x, 0 ≤ E x) {R B : ℝ}
    (hpos : ∀ᵐ x ∂volume.restrict (ball (0 : Plane) R), 0 < E x)
    {ε : ℕ → ℝ} (he : ∀ n, 0 < ε n) (he0 : Tendsto ε atTop (𝓝 0))
    (hb : ∀ n, (∫ x in ball (0 : Plane) R, ‖fderiv ℝ (fun y ↦ Real.log (E y + ε n)) x‖) ≤ B) :
    let G := fderiv ℝ (fun x ↦ Real.log (E x))
    IntegrableOn G (ball 0 R) ∧ (∫ x in ball 0 R, ‖G x‖) ≤ B ∧
    Tendsto (fun n ↦ ∫ x in ball 0 R, ‖fderiv ℝ (fun y ↦ Real.log (E y + ε n)) x - G x‖)
      atTop (𝓝 0) := by
  let D := ball (0 : Plane) R
  let μ := volume.restrict D
  let G := fderiv ℝ (fun x ↦ Real.log (E x))
  let V (n : ℕ) := fun y ↦ Real.log (E y + ε n)
  let A (n : ℕ) := fderiv ℝ (V n)
  have hc (n : ℕ) : ContDiff ℝ ∞ (V n) :=
    (hE.add contDiff_const).log fun x ↦ (add_pos_of_nonneg_of_pos (h0 x) (he n)).ne'
  have hAc (n : ℕ) : Continuous (A n) := (hc n).continuous_fderiv (by simp)
  have hAi (n : ℕ) : Integrable (A n) μ :=
    ((hAc n).continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
  have hf := hE.differentiable (by simp)
  have hA (n : ℕ) (x : Plane) : A n x = (E x + ε n)⁻¹ • fderiv ℝ E x := by
    change fderiv ℝ (fun y ↦ Real.log (E y + ε n)) x = _
    rw [fderiv.log ((hf x).add_const _) (add_pos_of_nonneg_of_pos (h0 x) (he n)).ne', fderiv_add_const]
  have hG (x : Plane) (hx : 0 < E x) : G x = (E x)⁻¹ • fderiv ℝ E x :=
    fderiv.log (hf x) hx.ne'
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ A n x) atTop (𝓝 (G x)) := by
    filter_upwards [hpos] with x hx
    simp only [hA, hG x hx]
    have hs : Tendsto (fun n ↦ E x + ε n) atTop (𝓝 (E x)) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := E x)).add he0
    exact (hs.inv₀ hx.ne').smul_const _
  have hmeas := aestronglyMeasurable_of_tendsto_ae (u := atTop)
    (fun n ↦ (hAc n).aestronglyMeasurable) hlim
  obtain ⟨hint, hB⟩ := integrable_of_ae_tendsto_uniform_integral_norm_bound hAi hb hlim hmeas
  refine ⟨hint, hB, ?_⟩
  have hbound (n : ℕ) : ∀ᵐ x ∂μ, ‖A n x - G x‖ ≤ 2 * ‖G x‖ := by
    filter_upwards [hpos] with x hx
    apply (norm_sub_le ..).trans
    rw [hA, hG x hx, norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx.le),
      Real.norm_of_nonneg (inv_nonneg.mpr (add_pos hx (he n)).le)]
    have ht := mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hx
      (le_add_of_nonneg_right (he n).le)) (norm_nonneg (fderiv ℝ E x))
    simp only [one_div] at ht
    linarith
  have h := tendsto_integral_of_dominated_convergence (μ := μ) (fun x ↦ 2 * ‖G x‖)
    (fun n ↦ ((hAc n).aestronglyMeasurable.sub hmeas).norm)
    (hint.norm.const_mul 2)
    (fun n ↦ (hbound n).mono fun x hx ↦ by simpa only [Pi.sub_apply, Real.norm_of_nonneg (norm_nonneg _)] using hx)
    (hlim.mono fun x hx ↦ by simpa only [Pi.sub_apply, sub_self, norm_zero] using (hx.sub_const (G x)).norm)
  simpa only [Pi.sub_apply, integral_zero] using h

end CriticalPoint
