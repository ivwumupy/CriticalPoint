module

public import CriticalPoint.Analysis.LocalLogEnergyOscillation
public import CriticalPoint.Analysis.SquareSobolevPoincare
import Mathlib.Tactic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-! The local first-moment estimates for centered planar dilations in §6.2. -/

public section
open Filter Set MeasureTheory Metric
open scoped Topology ContDiff Pointwise

namespace CriticalPoint

theorem exists_enclosing_square_sobolev (r : ℝ) (hr : 0 < r) :
    ∃ (K : Set Plane) (S : ℝ), IsCompact K ∧ ball (0 : Plane) r ⊆ K ∧ 0 < S ∧
      ∀ (f : Plane → ℝ) (U : Set Plane), IsOpen U → K ⊆ U → ContDiffOn ℝ ∞ f U →
      √(∫ x in K, (f x - ⨍ y in K, f y) ^ 2) ≤ S * ∫ x in K, ‖fderiv ℝ f x‖ := by
  let e := rectangleToPlane
  obtain ⟨b, hb⟩ := ((isCompact_closedBall (0 : Plane) r).image e.symm.continuous).isBounded.subset_ball 0
  have hb₀ : 0 < b := by
    have h := hb (mem_image_of_mem e.symm (mem_closedBall_self hr.le))
    simpa [mem_ball] using h
  let Q := Icc (-b) b ×ˢ Icc (-b) b
  let K := e '' Q
  have hQ : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have hK : IsCompact K := hQ.image e.continuous
  have hsub : ball (0 : Plane) r ⊆ K := by
    intro x hx
    refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
    have h := hb (mem_image_of_mem e.symm (ball_subset_closedBall hx))
    change dist (e.symm x) 0 < b at h
    rw [dist_zero_right, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs] at h
    exact ⟨⟨(abs_lt.mp h.1).1.le,(abs_lt.mp h.1).2.le⟩,
      ⟨(abs_lt.mp h.2).1.le,(abs_lt.mp h.2).2.le⟩⟩
  have hvol : volume.real K = (b - -b)^2 := by
    have hv : volume K = (volume : Measure (ℝ × ℝ)) Q := by
      have hp := rectangleToPlane_measurePreserving.measure_preimage hK.measurableSet.nullMeasurableSet
      simpa only [K, e, Set.preimage_image_eq _ rectangleToPlane.injective] using hp.symm
    rw [Measure.real, hv, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul]
    change volume.real (Icc (-b) b) * volume.real (Icc (-b) b) = _
    rw [Real.volume_real_Icc_of_le (by linarith), sq]
  refine ⟨K, 2 * ‖e.toContinuousLinearMap‖ + 1, hK, hsub, by positivity, ?_⟩
  intro f U hU hKU hf
  have h := plane_square_integral_sub_mean_sq_le (by linarith : -b < b) hU f
    (hf.of_le (by simp)) hKU
  rw [setAverage_eq, smul_eq_mul, ← div_eq_inv_mul, hvol]
  have hn : 0 ≤ ∫ x in K, ‖fderiv ℝ f x‖ := integral_nonneg fun _ ↦ norm_nonneg _
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, h.trans ?_⟩
  change 4 * (‖e.toContinuousLinearMap‖ * (∫ x in K, ‖fderiv ℝ f x‖))^2 ≤ _
  rw [show (4 : ℝ) = 2^2 by norm_num, ← mul_pow, ← mul_assoc]
  exact pow_le_pow_left₀ (by positivity) (by gcongr; linarith) 2

/-- The fixed-disk constants for the unit-mean normalized energy depend only
on the disk radius and the common Lorentzian estimate. -/
theorem unit_centered_local_logEnergy_bounds (r C : ℝ) (hr : 1 ≤ r) (hC : 0 < C) :
    ∃ B : ℝ, ∀ (f : Plane → ℝ), ContDiff ℝ ∞ f →
      (∀ H > 0, ∀ m : ℝ, ∀ K : Set Plane, IsCompact K →
        (∫ x in K, ‖fderiv ℝ f x‖ ^ 2 / (H ^ 2 + (f x - m) ^ 2)) ≤ C * Real.pi / H) →
      (∫ x in ball (0 : Plane) r, |f x - ⨍ y in ball (0 : Plane) 1, f y|) ≤ B ∧
      (∫ x in ball (0 : Plane) r, ‖fderiv ℝ f x‖) ≤ B := by
  obtain ⟨K, S, hK, hDK, hS, hsob⟩ := exists_enclosing_square_sobolev r (zero_lt_one.trans_le hr)
  let D := ball (0 : Plane) r
  let O := ball (0 : Plane) 1
  let a := volume.real O
  let d := volume.real D
  let B₂ := (4 * Real.pi * C * S ^ 2 * volume.real K ^ (1 / 2 : ℝ)) ^ 2
  let B₁ := volume.real K + B₂
  let G := 4 * Real.pi * C * S * volume.real K ^ (1 / 2 : ℝ)
  refine ⟨max (B₁ + d * (B₁ / a)) G, ?_⟩
  intro f hf hw
  let m := ⨍ y in K, f y
  let m₁ := ⨍ y in O, f y
  obtain ⟨hg, h₂⟩ := local_logEnergy_gradient_and_centered_moments hK hf.continuous.continuousOn
    (hf.continuous_fderiv (by simp)).continuousOn hC hS
    (hsob f univ isOpen_univ (subset_univ _) hf.contDiffOn) (fun H hH t ↦ hw H hH t K hK)
  have hOK : O ⊆ K := (ball_subset_ball hr).trans hDK
  have hi : IntegrableOn (fun x ↦ |f x - m|) K :=
    (hf.continuous.sub continuous_const).abs.continuousOn.integrableOn_compact hK
  have hbound : (∫ x in K, |f x - m|) ≤ B₁ := by
    calc
      _ ≤ ∫ x in K, 1 + (f x - m) ^ 2 := by
        apply integral_mono hi ((continuous_const.add ((hf.continuous.sub continuous_const).pow 2))
          |>.continuousOn.integrableOn_compact hK)
        intro x
        change |f x - m| ≤ 1 + (f x - m)^2
        nlinarith [sq_nonneg (|f x - m| - 1), sq_abs (f x - m), abs_nonneg (f x - m)]
      _ ≤ _ := by
        rw [integral_add (f := fun _ : Plane ↦ (1:ℝ)) (g := fun x ↦ (f x - m)^2)
          (integrableOn_const hK.measure_lt_top.ne)
          (((hf.continuous.sub continuous_const).pow 2).continuousOn.integrableOn_compact hK),
          setIntegral_const, smul_eq_mul, mul_one]
        exact add_le_add_right h₂ _
  have hb {U : Set Plane} (hU : U ⊆ K) : (∫ x in U, |f x - m|) ≤ B₁ :=
    (setIntegral_mono_set hi (.of_forall fun _ ↦ abs_nonneg _) (.of_forall hU)).trans hbound
  have ha : 0 < a := ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_ne_top
  have hfO : IntegrableOn f O := (hf.continuous.continuousOn.integrableOn_compact hK).mono_set hOK
  have hm : |m₁ - m| ≤ B₁ / a := by
    have hv := norm_integral_le_integral_norm (μ := volume.restrict O) (fun x ↦ f x - m)
    rw [integral_sub hfO (integrableOn_const measure_ball_ne_top), setIntegral_const, smul_eq_mul] at hv
    change |(∫ x in O, f x) - a * m| ≤ ∫ x in O, |f x - m| at hv
    change |(⨍ x in O, f x) - m| ≤ _
    rw [setAverage_eq, smul_eq_mul, ← div_eq_inv_mul]
    change |(∫ x in O, f x) / a - m| ≤ _
    rw [show (∫ x in O, f x) / a - m = ((∫ x in O, f x) - a * m) / a by field_simp,
      abs_div, abs_of_pos ha]
    exact div_le_div_of_nonneg_right (hv.trans (hb hOK)) ha.le
  constructor
  · apply le_trans _ (le_max_left ..)
    calc
      _ ≤ ∫ x in D, |f x - m| + |m₁ - m| := by
        apply integral_mono (((hf.continuous.sub continuous_const).abs.continuousOn.integrableOn_compact hK).mono_set hDK)
          ((hi.mono_set hDK).add (integrableOn_const measure_ball_ne_top))
        intro x
        change |f x - m₁| ≤ |f x - m| + |m₁ - m|
        simpa only [abs_sub_comm m m₁] using abs_sub_le (f x) m m₁
      _ ≤ _ := by
        rw [integral_add (hi.mono_set hDK) (integrableOn_const measure_ball_ne_top), setIntegral_const, smul_eq_mul]
        exact add_le_add (hb hDK) (mul_le_mul_of_nonneg_left hm ENNReal.toReal_nonneg)
  · apply le_trans _ (le_max_right ..)
    exact (setIntegral_mono_set ((hf.continuous_fderiv (by simp)).norm.continuousOn.integrableOn_compact hK)
      (.of_forall fun _ ↦ norm_nonneg _) (.of_forall hDK)).trans hg

/-- Dilation cancels the Jacobian against the squared derivative in dimension two.
Consequently a single global family of Lorentzian estimates gives uniform local
first moments for every positive dilation of every smooth regularization. -/
theorem dilated_local_logEnergy_bounds (r C : ℝ) (hr : 1 ≤ r) (hC : 0 < C) :
    ∃ B : ℝ, ∀ (v : Plane → ℝ), ContDiff ℝ ∞ v →
      (∀ H > 0, ∀ m : ℝ,
        let L := fun x ↦ ‖fderiv ℝ v x‖ ^ 2 / (H ^ 2 + (v x - m) ^ 2)
        Integrable L volume ∧ (∫ x, L x) ≤ C * Real.pi / H) →
      ∀ R > (0 : ℝ), let f := fun x : Plane ↦ v (R • x)
      (∫ x in ball (0 : Plane) r, |f x - ⨍ y in ball (0 : Plane) 1, f y|) ≤ B ∧
      (∫ x in ball (0 : Plane) r, ‖fderiv ℝ f x‖) ≤ B := by
  obtain ⟨B, hb⟩ := unit_centered_local_logEnergy_bounds r C hr hC
  refine ⟨B, fun v hv hL R hR ↦ hb _ (hv.comp (contDiff_id.const_smul R)) ?_⟩
  intro H hH m K _
  let L := fun x ↦ ‖fderiv ℝ v x‖ ^ 2 / (H ^ 2 + (v x - m) ^ 2)
  have hdim : Module.finrank ℝ Plane = 2 := by simp [Plane]
  have hi := Measure.setIntegral_comp_smul_of_pos volume L K hR
  rw [hdim, smul_eq_mul] at hi
  calc
    _ = ∫ x in K, R ^ 2 * L (R • x) := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [fderiv_comp_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hR, mul_pow]
      dsimp only [L]
      ring
    _ = ∫ x in R • K, L x := by
      rw [integral_const_mul, hi, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hR.ne'), one_mul]
    _ ≤ ∫ x, L x := setIntegral_le_integral (hL H hH m).1
      (.of_forall fun x ↦ by dsimp [L]; positivity)
    _ ≤ _ := (hL H hH m).2

end CriticalPoint
