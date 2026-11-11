module

public import CriticalPoint.Analysis.DilatedLogEnergyGrowth
public import CriticalPoint.Asymptotics.PlanarDilationBalances
public import CriticalPoint.Asymptotics.WavelengthPolynomialGrowth
public import CriticalPoint.Analysis.HelmholtzCriticalNodalSet

/-! The dyadic logarithmic mean estimate for the spherical wavelength limit. -/

public section
open Real Metric Filter MeasureTheory Set
open scoped Manifold ContDiff Topology

namespace CriticalPoint.SphereWavelengthSequence

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
    [CompactSpace M] [T2Space M] {g : SmoothMetric M} (s : SphereWavelengthSequence g)

/-- Equation (6.8) for the normalized spherical wavelength limit. -/
theorem complex_wavelength_log_mean_growth
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (J : Plane ≃ₗᵢ[ℝ] ℂ)
    {U : ℂ → ℝ} (hU : ContDiff ℝ ∞ U) (he : ∀ z, -Laplacian.laplacian U z = U z)
    (hn : U ≠ 0)
    (hu : ∀ K : Set Plane, IsCompact K → TendstoUniformlyOn (s.rescaled ∘ φ) (U ∘ J) atTop K)
    (hj : ∀ K : Set Plane, IsCompact K → ∀ k ≤ 2, TendstoUniformlyOn
      (fun j ↦ iteratedFDeriv ℝ k (s.rescaled (φ j))) (iteratedFDeriv ℝ k (U ∘ J)) atTop K) :
    ∀ ε > 0, ∃ C : ℝ, ∀ r ≥ 1,
      diskMean (fun z ↦ log (helmholtzEnergy U z)) r ≤ C + ε * log r := by
  let v := fun z ↦ log (helmholtzEnergy U z)
  obtain ⟨_, hC⟩ := s.complex_wavelength_log_disk_bounds hφ J hU hu hj
    (fun R _ ↦ positive_ae_of_finite_energy_zeros (finite_helmholtz_energy_zeros U hU he hn) (2*R))
  have hi (r : ℝ) (hr : 0 < r) : IntegrableOn v (ball 0 r) := by
    have h := (hC (r/2) (half_pos hr)).1
    rwa [show 2*(r/2) = r by ring] at h
  exact (diskMean_growth_of_two_disk_dilation_balances hi
    (s.planar_dilation_balances hφ J hU he hn hu hj)).2

end CriticalPoint.SphereWavelengthSequence
