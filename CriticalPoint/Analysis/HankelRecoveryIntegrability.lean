module

public import CriticalPoint.Analysis.HankelHeadGrowth
public import CriticalPoint.Analysis.PolarEnergyRegions
public import CriticalPoint.Analysis.AngularKernelOuterBound
import Mathlib.Tactic

/-! Absolute convergence of the radial recovery pairing in (7.5). -/

public section
open MeasureTheory Set Real Metric
open scoped ContDiff

namespace CriticalPoint

/-- The disk Dirichlet bound of Proposition 7.3 at exponent one half suffices
for absolute convergence, by the exterior estimate (7.7). -/
theorem integrable_polarEnergyMode_recoveryKernel {E : ℂ → ℝ} (hE : ContDiff ℝ ∞ E)
    (hgrad : ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R →
      (∫ z in ball (0 : ℂ) R, ‖fderiv ℝ E z‖ ^ 2) ≤ C * R ^ ((1 / 2) : ℝ))
    (m j : ℤ) :
    Integrable (fun r ↦ polarEnergyMode E (m+j-4) r * angularRecoveryKernel m j r)
      hankelMeasure := by
  obtain ⟨C, hC, hgrad⟩ := hgrad
  let G := fun z ↦ ‖fderiv ℝ E z‖ ^ 2
  let D := polarEnergyMode E (m+j-4)
  have hc : Continuous G := (hE.continuous_fderiv (by simp)).norm.pow 2
  have hi (R : ℝ) : IntegrableOn G (ball 0 R) :=
    (hc.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) R)).mono_set
      ball_subset_closedBall
  have hs (t : ℝ) (ht : 1 ≤ t) :
      (norm : ℂ → ℝ) ⁻¹' Ioc 0 (2*t) ⊆ ball 0 (4*t) := by
    intro z hz
    rw [mem_ball, dist_zero_right]
    linarith [hz.2]
  have hD (t : ℝ) (ht : 1 ≤ t) : MemLp D 2 (hankelMeasure.restrict (Ioc 0 (2*t))) :=
    memLp_polarEnergyMode_restrict hE measurableSet_Ioc ((hi _).mono_set (hs t ht)) _
  let B := (2*π)⁻¹ * C * (4 : ℝ)^((1/2) : ℝ)
  have hb (t : ℝ) (ht : 1 ≤ t) :
      (∫ r in Ioc 0 (2*t), ‖D r‖^2 ∂hankelMeasure) ≤ B*t^((1/2) : ℝ) := by
    have h := (integral_polarEnergyMode_finset_le hE measurableSet_Ioc
      ((hi _).mono_set (hs t ht)) {m+j-4}).2
    simp only [Finset.sum_singleton] at h
    apply h.trans
    have hg := (setIntegral_mono_set (hi (4*t)) (.of_forall fun _ ↦ sq_nonneg _)
      (.of_forall (hs t ht))).trans (hgrad _ (by linarith))
    apply (mul_le_mul_of_nonneg_left hg (inv_nonneg.mpr (mul_pos zero_lt_two pi_pos).le)).trans_eq
    dsimp only [B]
    rw [Real.mul_rpow (by norm_num) (by linarith : 0 ≤ t)]
    ring
  obtain ⟨K, hK, hz⟩ := angularRecoveryKernel_outer_value j
  have hout (r : ℝ) (hr : 1 ≤ r) :
      ‖angularRecoveryKernel m j r‖ ≤ K * (1 + |(m:ℝ)|)^2 * r^(-(3/2):ℝ) := by
    have hp : 0 < r := by linarith
    rw [Real.rpow_neg hp.le, show (3/2:ℝ) = 1 + 1/2 by norm_num, Real.rpow_add hp,
      Real.rpow_one, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
    exact hz m r hp
  have hZ := memLp_angularRecoveryKernel m j
  have hext := (radial_pairing_exterior D _ (K := K*(1+|(m:ℝ)|)^2) (by positivity)
    (show 0 ≤ B by dsimp [B]; positivity) hD hZ hout hb (R := 1) le_rfl).1
  have hint : IntegrableOn (fun r ↦ D r * angularRecoveryKernel m j r) (Ioc 0 1)
      hankelMeasure :=
    IntegrableOn.mono_set ((hD 1 le_rfl).integrable_mul (hZ.restrict _))
      (Ioc_subset_Ioc_right (by norm_num : (1:ℝ) ≤ 2*1))
  have h := hint.union hext
  rw [Ioc_union_Ioi_eq_Ioi zero_le_one, IntegrableOn] at h
  have hr : hankelMeasure.restrict (Ioi 0) = hankelMeasure := by
    simp [hankelMeasure, restrict_withDensity measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
  rwa [hr] at h

end CriticalPoint
