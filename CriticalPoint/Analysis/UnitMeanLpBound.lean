module

public import CriticalPoint.Analysis.DilationLocalBounds
import Mathlib.Tactic

/-! Changing the centering domain in the local scalar estimates of Proposition 6.7. -/

public section
open Set MeasureTheory Metric
open scoped ENNReal

namespace CriticalPoint

/-- A uniform sixth-moment bound after centering on an enclosing compact set gives
one on the disk of radius `r` after centering on the unit disk. -/
theorem exists_unit_mean_L6_bound {r : ℝ} (hr : 1 ≤ r) {K : Set Plane}
    (hK : IsCompact K) (hsub : ball 0 r ⊆ K) (C : ℝ) :
    ∃ B : ℝ, ∀ (f : Plane → ℝ), MemLp f 6 (volume.restrict K) →
      eLpNorm (fun x ↦ f x - ⨍ y in K, f y) 6 (volume.restrict K) ≤ ENNReal.ofReal C →
      eLpNorm (fun x ↦ f x - ⨍ y in ball 0 1, f y) 6 (volume.restrict (ball 0 r)) ≤
        ENNReal.ofReal B := by
  let D := ball (0 : Plane) 1
  let V := ball (0 : Plane) r
  let a := ‖(volume.real D)⁻¹‖ₑ
  let b := volume D ^ (5/6 : ℝ)
  let d := volume V ^ (1/6 : ℝ)
  let P := ENNReal.ofReal C
  have ha : a ≠ ⊤ := enorm_ne_top
  have hb : b ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) measure_ball_ne_top
  have hd : d ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) measure_ball_ne_top
  have hP : P ≠ ⊤ := ENNReal.ofReal_ne_top
  have hbound : P + a * (P * b) * d ≠ ⊤ := by finiteness
  refine ⟨(P + a * (P * b) * d).toReal, fun f hf hc ↦ ?_⟩
  rw [ENNReal.ofReal_toReal hbound]
  let m := ⨍ y in K, f y
  let g := fun x ↦ f x - m
  have hDK : D ⊆ K := (ball_subset_ball hr).trans hsub
  let : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have hi : IntegrableOn f D := (hf.integrable (by norm_num)).mono_measure (volume.restrict_mono_set hDK)
  have hm : (⨍ y in D, f y) - m = ⨍ y in D, g y := by
    change _ = ⨍ y in D, (f - (fun _ : Plane ↦ m)) y
    rw [setAverage_sub hi (integrableOn_const measure_ball_ne_top),
      setAverage_const (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_ne_top]
  have hg : AEStronglyMeasurable g (volume.restrict D) :=
    ((hf.aestronglyMeasurable.mono_measure (volume.restrict_mono_set hDK)).sub
      aestronglyMeasurable_const)
  have he : eLpNorm g 6 (volume.restrict D) ≤ P :=
    (eLpNorm_mono_measure _ (volume.restrict_mono_set hDK)).trans hc
  have havg : ‖⨍ y in D, g y‖ₑ ≤ a * (P*b) := by
    rw [setAverage_eq, enorm_smul]
    gcongr
    apply (enorm_integral_le_lintegral_enorm _).trans
    rw [← eLpNorm_one_eq_lintegral_enorm hg]
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1:ℝ≥0∞) ≤ 6) hg
    apply h.trans
    norm_num only [ENNReal.toReal_one, ENNReal.toReal_ofNat, Measure.restrict_apply_univ,
      one_div_one] at *
    exact mul_le_mul he (by dsimp only [b]; norm_num) zero_le zero_le
  have hrewrite : (fun x ↦ f x - ⨍ y in D, f y) = g - fun _ ↦ ⨍ y in D, g y := by
    ext x
    simp only [Pi.sub_apply, g, ← hm]
    ring
  change eLpNorm (fun x ↦ f x - ⨍ y in D, f y) 6 (volume.restrict V) ≤ _
  rw [hrewrite]
  apply (eLpNorm_sub_le (by norm_num)).trans
  apply add_le_add ((eLpNorm_mono_measure _ (volume.restrict_mono_set hsub)).trans hc)
  rw [eLpNorm_const' _ (by norm_num) (by norm_num), Measure.restrict_apply_univ]
  exact mul_le_mul havg (by norm_num [d]) zero_le zero_le

end CriticalPoint
