module

public import CriticalPoint.Analysis.HolderMollifierPairing
import Mathlib.Tactic

/-! Mollification of the second row in the planar determinant pairing. -/

public section
open MeasureTheory Set Filter Metric ContinuousLinearMap
open scoped Topology Convolution ENNReal

namespace CriticalPoint

/-- An integral translation bound for a pair of rows controls the error of
mollifying the second row by the outer radius of the normalized bump. -/
theorem abs_mollified_det_sub_le (p q a b : ℂ → ℝ)
    (hp : MemLp p 2 volume) (hq : MemLp q 2 volume)
    (ha : MemLp a 2 volume) (hb : MemLp b 2 volume)
    {C : ℝ} (hC : 0 ≤ C)
    (hshift : ∀ h : ℂ, |(∫ x, p x * b (x+h) - q x * a (x+h)) -
      (∫ x, p x * b x - q x * a x)| ≤ C * ‖h‖)
    (φ : ContDiffBump (0 : ℂ)) :
    |((∫ x, p x * (b ⋆[lsmul ℝ ℝ, volume] φ.normed volume) x) -
      (∫ x, q x * (a ⋆[lsmul ℝ ℝ, volume] φ.normed volume) x)) -
      (∫ x, p x * b x - q x * a x)| ≤ C * φ.rOut := by
  let P (h : ℂ) := ∫ x, p x * b (x + h)
  let Q (h : ℂ) := ∫ x, q x * a (x + h)
  have hcP : Continuous P := continuous_integral_translate_of_holder hp hb (by norm_num)
  have hcQ : Continuous Q := continuous_integral_translate_of_holder hq ha (by norm_num)
  have hdet (h : ℂ) :
      (∫ x, p x * b (x+h) - q x * a (x+h)) = P h - Q h := by
    exact integral_sub (hp.integrable_mul (hb.comp_measurePreserving
      (measurePreserving_add_right volume h))) (hq.integrable_mul
      (ha.comp_measurePreserving (measurePreserving_add_right volume h)))
  have hz : (∫ x, p x * b x - q x * a x) = P 0 - Q 0 := by simpa using hdet 0
  have hloc (h : ℂ) (hh : h ∈ ball (0 : ℂ) φ.rOut) :
      dist ((P - Q) h) ((P - Q) 0) ≤ C * φ.rOut := by
    rw [Real.dist_eq]
    change |(P h - Q h) - (P 0 - Q 0)| ≤ _
    rw [← hdet, ← hz]
    exact (hshift h).trans (mul_le_mul_of_nonneg_left (le_of_lt (by simpa using hh)) hC)
  have h := φ.dist_normed_convolution_le (μ := volume) (hcP.sub hcQ).aestronglyMeasurable hloc
  let κ := φ.normed volume
  have hi {T : ℂ → ℝ} (hT : Continuous T) :
      Integrable (fun x ↦ κ x * T ((0 : ℂ) - x)) volume :=
    (φ.continuous_normed.mul (hT.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      φ.hasCompactSupport_normed.mul_right
  have hsplit : (κ ⋆[lsmul ℝ ℝ, volume] (P - Q)) 0 =
      (κ ⋆[lsmul ℝ ℝ, volume] P) 0 - (κ ⋆[lsmul ℝ ℝ, volume] Q) 0 := by
    simp only [convolution_lsmul, smul_eq_mul, Pi.sub_apply, mul_sub]
    exact integral_sub (hi hcP) (hi hcQ)
  rw [integral_pairing_convolution_of_holder hp hb (by norm_num) (by norm_num) φ.integrable_normed,
    integral_pairing_convolution_of_holder hq ha (by norm_num) (by norm_num) φ.integrable_normed, hz]
  change |((κ ⋆[lsmul ℝ ℝ, volume] P) 0 - (κ ⋆[lsmul ℝ ℝ, volume] Q) 0) - (P 0 - Q 0)| ≤ _
  rw [← hsplit]
  exact h

end CriticalPoint
