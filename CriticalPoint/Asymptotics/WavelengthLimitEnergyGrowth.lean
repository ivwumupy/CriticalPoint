module

public import CriticalPoint.Analysis.AnnularEnergyCircle
public import CriticalPoint.Analysis.HelmholtzInteriorGradient
public import CriticalPoint.Asymptotics.AnnularPeakBound
import Mathlib.Tactic

/-! Gu–Yau, Proposition 7.2, from the disk estimates of Propositions 6.7 and 6.9. -/

public section
open Filter Metric Set MeasureTheory Real
open scoped Manifold ContDiff Topology
namespace CriticalPoint.SphereWavelengthSequence

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
    {g : SmoothMetric M} (s : SphereWavelengthSequence g)

/-- The logarithmic mean and scale-invariant disk estimates give pointwise
subpolynomial growth of the energy of a normalized wavelength limit. -/
theorem energy_growth_of_log_disk_estimates {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (J : Plane ≃ₗᵢ[ℝ] ℂ) {U : ℂ → ℝ} (hU : ContDiff ℝ ∞ U)
    (he : ∀ z, -Laplacian.laplacian U z = U z)
    (hlim : ∀ K : Set Plane, IsCompact K →
      TendstoUniformlyOn (s.rescaled ∘ φ) (U ∘ J) atTop K)
    (hfinite : ∀ R ≥ 1, ({z | helmholtzEnergy U z = 0} ∩ closedBall 0 (2 * R)).Finite)
    {v : ℂ → ℝ} (hv : ∀ z, v z = log (helmholtzEnergy U z))
    (hint : ∀ R ≥ 1, IntegrableOn v (ball 0 (2 * R)) volume)
    {C : ℝ} (hbound : ∀ R ≥ 1, let F := fun z ↦ |v z - diskMean v (2 * R)| + R * ‖fderiv ℝ v z‖
      IntegrableOn F (ball 0 (2 * R)) volume ∧ (∫ z in ball 0 (2 * R), F z) ≤ C * R ^ 2)
    (hmean : ∀ ε > 0, ∃ B : ℝ, ∀ R ≥ 1, diskMean v R ≤ B + ε * log R)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B > (0 : ℝ), ∀ x, helmholtzEnergy U x ≤ B * (1 + ‖x‖) ^ ε := by
  have hEn : ContDiff ℝ ∞ (helmholtzEnergy U) := by
    have hG := hU.fderiv_right (m := ∞) (by simp)
    have h := ((InnerProductSpace.toDual ℝ ℂ).symm.toContinuousLinearEquiv.contDiff.comp hG).norm_sq ℝ
    apply (hU.pow 2).add
    change ContDiff ℝ ∞ (fun z ↦ ‖(InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ U z)‖ ^ 2) at h
    simpa only [LinearIsometryEquiv.norm_map] using h
  have hnon (z : ℂ) : 0 ≤ helmholtzEnergy U z := by unfold helmholtzEnergy; positivity
  have hcir (R : ℝ) (hR : 1 ≤ R) : ∃ r ∈ Ioo R (2 * R), ∀ x : Plane, ‖x‖ = r →
      (U ∘ J) x ^ 2 ≤ exp ((1 + 4 * π) * C) * exp (diskMean v (2 * R)) := by
    have hR' := zero_lt_one.trans_le hR
    have hv' : v = fun z ↦ log (helmholtzEnergy U z) := funext hv
    obtain ⟨r, hr, _, hc, _⟩ := exists_annular_log_energy_circle (v := v)
      (E := helmholtzEnergy U) hR' (hfinite R hR)
      (fun z hz ↦ by rw [hv']; exact (hEn.contDiffAt.of_le (by simp)).log hz)
      (fun z hz ↦ by rw [hv, exp_log (lt_of_le_of_ne (hnon z) (Ne.symm hz))])
      (hint R hR) ((hEn.continuous.continuousOn.integrableOn_compact (isCompact_closedBall ..)).mono_set
        ball_subset_closedBall) (hbound R hR).1 (hbound R hR).2
    refine ⟨r, hr, fun x hx ↦ ?_⟩
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans
      (hc (J x) (by simpa using hx))
  apply helmholtz_energy_polynomial_growth hU he _ hε
  intro δ hδ
  obtain ⟨B, hB, h⟩ := s.polynomial_growth_of_log_energy_circles hφ
    (hU.continuous.comp J.continuous) hlim (exp_pos _).le hcir hmean hδ
  exact ⟨B, hB, fun x ↦ by simpa using h (J.symm x)⟩

end CriticalPoint.SphereWavelengthSequence
