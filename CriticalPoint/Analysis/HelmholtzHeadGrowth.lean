module

public import CriticalPoint.Analysis.HankelHeadGrowth
public import CriticalPoint.Analysis.PolarEnergyRegions
public import CriticalPoint.Analysis.AngularKernelOuterBound
public import CriticalPoint.Analysis.AngularKernelSquareMass
import Mathlib.Tactic

/-! Proposition 7.7 under the Dirichlet growth and column recovery identities. -/

public section
open MeasureTheory Set Real Filter
open scoped ContDiff

namespace CriticalPoint

/-- The disk Dirichlet bound of Proposition 7.3 and the Hankel identity of
Proposition 7.6 imply subpolynomial growth of the squared Fourier coefficients. -/
theorem helmholtz_coefficient_head_growth (c : ℤ → ℂ) (E : ℂ → ℝ)
    (hE : ContDiff ℝ ∞ E) {n : ℕ} (j : Fin n → ℤ) (η : Fin n → ℂ)
    (hrec : ∀ m, c m = ∑ i, η i * angularProductColumn c (j i) m)
    (hrep : ∀ i m, angularProductColumn c (j i) m =
      2 * ∫ r, polarEnergyMode E (m+j i-4) r * angularRecoveryKernel m (j i) r ∂hankelMeasure)
    (hgrad : ∀ δ : ℝ, 0 < δ → ∃ B : ℝ, 0 ≤ B ∧ ∀ R : ℝ, 1 ≤ R →
      (∫ z in Metric.ball (0 : ℂ) R, ‖fderiv ℝ E z‖^2) ≤ B * R^δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℝ, 1 ≤ M → ∀ T : Finset ℤ, (∀ m ∈ T, |(m:ℝ)| ≤ M) →
      ∑ m ∈ T, ‖c m‖^2 ≤ C * M^ε := by
  let G := fun z ↦ ‖fderiv ℝ E z‖^2
  have hg : Continuous G := (hE.continuous_fderiv (by simp)).norm.pow 2
  have hI (R : ℝ) : IntegrableOn G (Metric.ball 0 R) :=
    (hg.continuousOn.integrableOn_compact (isCompact_closedBall (0:ℂ) R)).mono_set
      Metric.ball_subset_closedBall
  have hsub (R : ℝ) (hR : 1 ≤ R) :
      (norm : ℂ → ℝ) ⁻¹' Ioc 0 R ⊆ Metric.ball 0 (2*R) := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right]
    linarith [hz.2]
  apply coefficient_sq_head_of_hankel_bounds c j η hrec
    (fun i m ↦ polarEnergyMode E (m+j i-4)) (fun i m ↦ angularRecoveryKernel m (j i)) hrep
    (fun i m R hR ↦ memLp_polarEnergyMode_restrict hE measurableSet_Ioc
      ((hI _).mono_set (hsub R hR)) _)
    (fun i m ↦ memLp_angularRecoveryKernel m (j i)) _ _ hε
  · intro i
    obtain ⟨K,hK,h⟩ := angularRecoveryKernel_outer_value (j i)
    refine ⟨4,K,by norm_num,hK.le,fun m R _ ↦ ?_,fun m r hr ↦ ?_⟩
    · exact (setIntegral_le_integral ((memLp_angularRecoveryKernel m (j i)).integrable_norm_pow
        (by norm_num)) (.of_forall fun _ ↦ sq_nonneg _)).trans (angularRecoveryKernel_square_mass m (j i))
    · have hr₀ : 0 < r := by linarith
      rw [Real.rpow_neg hr₀.le, show (3/2:ℝ) = 1 + 1/2 by norm_num, Real.rpow_add hr₀,
        Real.rpow_one, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
      exact h m r hr₀
  · intro δ hδ i
    obtain ⟨B,hB,h⟩ := hgrad δ hδ
    refine ⟨(2*π)⁻¹*B*(2:ℝ)^δ,by positivity, fun R hR T ↦ ?_⟩
    have hreg := integral_shifted_polarEnergyMode_le hE measurableSet_Ioc
      ((hI _).mono_set (hsub R hR)) T (j i)
    apply hreg.trans
    have hg' := (setIntegral_mono_set (hI (2*R)) (.of_forall fun _ ↦ sq_nonneg _)
      (.of_forall (hsub R hR))).trans (h _ (by linarith))
    calc
      _ ≤ (2*π)⁻¹*(B*(2*R)^δ) := mul_le_mul_of_nonneg_left hg' (by positivity)
      _ = _ := by rw [Real.mul_rpow (by norm_num) (by linarith : 0 ≤ R)]; ring

end CriticalPoint
