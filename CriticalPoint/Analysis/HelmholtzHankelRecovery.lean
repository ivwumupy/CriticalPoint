module

public import CriticalPoint.Analysis.HankelRecoveryIntegrability
public import CriticalPoint.Analysis.HankelTruncationExterior
public import CriticalPoint.Analysis.HankelTruncationLocal

/-! Proposition 7.6 of Gu–Yau, recovering each quadratic coefficient by a radial integral. -/

public section
open Complex Filter MeasureTheory Metric Set
open scoped ContDiff Topology
namespace CriticalPoint

/-- Equation (7.5) for the full expansion. The finite expansion identity passes
to the limit on disks by smooth convergence and on their complements by (7.6). -/
theorem helmholtz_hankel_recovery {U : ℂ → ℝ} (hU : ContDiff ℝ ∞ U)
    {c : ℤ → ℂ} (hc : ∀ m r, 0 ≤ r → angularFourierMode U m r = c m * besselJ m r)
    (hs : ∀ m, c (-m) = (-1 : ℂ)^m * star (c m))
    {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ z, helmholtzEnergy U z ≤ B * (1 + ‖z‖)^((1/4) : ℝ))
    (hgrad : ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R →
      (∫ z in ball (0 : ℂ) R, ‖fderiv ℝ (helmholtzEnergy U) z‖^2) ≤ C * R^((1/2) : ℝ))
    (m j : ℤ) :
    angularProductColumn c j m = 2 * ∫ r,
      polarEnergyMode (helmholtzEnergy U) (m+j-4) r * angularRecoveryKernel m j r ∂hankelMeasure := by
  obtain ⟨C, _, htail⟩ := finite_radialRecoveryIntegral_exterior (hU.of_le (by simp))
    hc hs hB hg m j
  apply angularProductColumn_eq_radialRecoveryIntegral_of_tail symmetricBesselSupport
    tendsto_symmetricBesselSupport c m j (polarFourierCoeff (helmholtzEnergy U) (m+j-4))
    (integrable_polarEnergyMode_recoveryKernel (contDiff_helmholtzEnergy hU) hgrad m j)
    (fun R _ ↦ tendsto_symmetric_local_radialRecoveryIntegral hU hc hs m j R)
    (b := fun R : ℝ ↦ C * R^(-1/4 : ℝ))
  · simpa only [neg_div, mul_zero] using
      (tendsto_rpow_neg_atTop (by norm_num : 0 < (1/4 : ℝ))).const_mul C
  · intro R hR
    exact .of_forall fun S ↦ htail R hR (symmetricBesselSupport S)

end CriticalPoint
