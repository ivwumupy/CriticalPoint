module

public import CriticalPoint.Analysis.LocalLogEnergyOscillation
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic

/-! Local absorption at the exponents used in the projection balances. -/

public section
open MeasureTheory Set Real
open scoped ENNReal ContDiff
namespace CriticalPoint

/-- On a compact Sobolev–Poincaré domain, the translated Lorentzian budget
of a nonnegative majorant of the gradient controls its three-halves norm
and the sixth norm of the centered logarithm. -/
theorem local_weighted_gradient_three_halves {K : Set Plane} (hK : IsCompact K)
    {S C : ℝ} (hS : 0 < S) (hC : 0 < C)
    (hs : ∀ f : Plane → ℝ, ContDiff ℝ ∞ f →
      lpNorm (fun x ↦ f x - ⨍ y in K, f y) 6 (volume.restrict K) ≤
        S * lpNorm (fderiv ℝ f) (3/2) (volume.restrict K)) :
    ∃ B > (0 : ℝ), ∀ (v A : Plane → ℝ), ContDiff ℝ ∞ v → Measurable A →
      (∀ x, ‖fderiv ℝ v x‖ ≤ A x) →
      (∀ H > (0:ℝ), ∀ m : ℝ, Integrable (fun x ↦ A x^2 / (H^2+(v x-m)^2)) ∧
        (∫ x, A x^2 / (H^2+(v x-m)^2)) ≤ C*π/H) →
      eLpNorm A (3/2) (volume.restrict K) ≤ ENNReal.ofReal B ∧
      eLpNorm (fun x ↦ v x - ⨍ y in K, v y) 6 (volume.restrict K) ≤ ENNReal.ofReal B := by
  let μ := volume.restrict K
  let : IsFiniteMeasure μ := ⟨by simpa only [μ, Measure.restrict_apply_univ] using hK.measure_lt_top⟩
  let D := 4 * π * C * S * μ.real univ ^ (1 / 6 : ℝ)
  let F := 4 * π * C * S^2 * μ.real univ ^ (1 / 6 : ℝ)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  refine ⟨1 + D + F, by linarith, ?_⟩
  intro v A hv hA hmajor hlor
  let m := ⨍ y in K, v y
  let w := fun x ↦ v x - m
  have hw : Continuous w := hv.continuous.sub continuous_const
  let H := 4 * π * C * S^2
  have hH : 0 < H := by dsimp [H]; positivity
  let P := fun x ↦ √(H^2 + w x^2)
  let T := fun x ↦ A x / P x
  have hp : Continuous P := (continuous_const.add (hw.pow 2)).sqrt
  have hp0 (x : Plane) : 0 < P x := sqrt_pos.mpr (by positivity [hH])
  have ht : Measurable T := hA.div hp.measurable
  have he (x : Plane) : T x ^ 2 = A x ^ 2 / (H ^ 2 + (v x - m)^2) := by
    dsimp only [T, P, w]
    rw [div_pow, sq_sqrt (by positivity)]
  obtain ⟨hi,hb⟩ := hlor H hH m
  simp_rw [← he] at hi hb
  have hT : MemLp T 2 μ := (memLp_two_iff_integrable_sq ht.aestronglyMeasurable).mpr hi.integrableOn
  have hL : (∫ x, T x ^ 2 ∂μ) ≤ C*π/H := (setIntegral_le_integral hi (.of_forall fun x ↦
    sq_nonneg (T x))).trans hb
  have hcompact {f : Plane → ℝ} (hf : Continuous f) (p : ℝ≥0∞) : MemLp f p μ := by
    obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
    exact MemLp.of_bound hf.aestronglyMeasurable B ((ae_restrict_mem hK.measurableSet).mono hB)
  have hA2 : MemLp A 2 μ := by
    have eq : A = fun x ↦ P x * T x := by
      funext x
      dsimp only [T]
      field_simp [(hp0 x).ne']
    rw [eq]
    exact (hcompact hp ⊤).mul hT
  have hAp := hA2.mono_exponent (show (3:ℝ≥0∞)/2 ≤ 2 by
    rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]; norm_num)
  have hSob := (hs v hv).trans (mul_le_mul_of_nonneg_left (lpNorm_mono_real hAp hmajor) hS.le)
  have h := weighted_gradient_absorption_lp μ (3/2) (by norm_num) (by norm_num) A w C S hC hS
  have hp' : ENNReal.ofReal (3/2:ℝ) = 3/2 := by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  norm_num only [show (2*(3/2)/(2-3/2) : ℝ) = 6 by norm_num, hp', ENNReal.ofReal_ofNat] at h
  obtain ⟨hg,hw'⟩ := h hAp (hcompact hw 6) hSob hT hL
  have hbound {f : Plane → ℝ} {p : ℝ≥0∞} (hf : MemLp f p μ) {B : ℝ}
      (h : lpNorm f p μ ≤ B) : eLpNorm f p μ ≤ ENNReal.ofReal B := by
    rw [← ENNReal.ofReal_toReal hf.ne]
    exact ENNReal.ofReal_le_ofReal (by simpa only [toReal_eLpNorm] using h)
  exact ⟨hbound hAp (hg.trans (show D ≤ 1 + D + F by linarith)),
    hbound (hcompact hw 6) (hw'.trans (show F ≤ 1 + D + F by linarith))⟩

end CriticalPoint
