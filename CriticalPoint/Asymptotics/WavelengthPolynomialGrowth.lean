module

public import CriticalPoint.Asymptotics.WavelengthLimitEnergyGrowth
public import CriticalPoint.Asymptotics.WavelengthGoodCircles
public import CriticalPoint.Asymptotics.WavelengthEnergyJets

/-! The growth and good-circle estimates of §7 for the complex wavelength limit. -/

public section
open Filter MeasureTheory Metric Set Real
open scoped Manifold ContDiff Topology

namespace CriticalPoint

/-- Isolated energy zeros form a null set on each disk. -/
theorem positive_ae_of_finite_energy_zeros {U : ℂ → ℝ}
    (hf : ∀ r : ℝ, ({z | helmholtzEnergy U z = 0} ∩ closedBall 0 r).Finite)
    (r : ℝ) : ∀ᵐ z ∂volume.restrict (ball 0 r), 0 < helmholtzEnergy U z := by
  apply (ae_restrict_iff' measurableSet_ball).mpr
  have hz0 : ∀ᵐ z ∂volume, z ∉ {z | helmholtzEnergy U z = 0} ∩ closedBall 0 r := by
    simpa only [ae_iff, not_not, ofPred_mem_eq] using (hf r).measure_zero volume
  filter_upwards [hz0] with z hz hball
  have hn : helmholtzEnergy U z ≠ 0 := fun h ↦ hz ⟨h, ball_subset_closedBall hball⟩
  exact lt_of_le_of_ne (by unfold helmholtzEnergy; positivity) hn.symm

namespace SphereWavelengthSequence

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
    [CompactSpace M] [T2Space M] {g : SmoothMetric M} (s : SphereWavelengthSequence g)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (J : Plane ≃ₗᵢ[ℝ] ℂ)
    {U : ℂ → ℝ} (hU : ContDiff ℝ ∞ U)
    (hu : ∀ K : Set Plane, IsCompact K → TendstoUniformlyOn (s.rescaled ∘ φ) (U ∘ J) atTop K)
    (hj : ∀ K : Set Plane, IsCompact K → ∀ k ≤ 2, TendstoUniformlyOn
      (fun j ↦ iteratedFDeriv ℝ k (s.rescaled (φ j))) (iteratedFDeriv ℝ k (U ∘ J)) atTop K)

include hφ hU hu hj in
/-- Proposition 6.7 in the complex coordinates of the Fourier–Bessel expansion. -/
theorem complex_wavelength_log_disk_bounds
    (hp : ∀ R > (0 : ℝ), ∀ᵐ z ∂volume.restrict (ball 0 (2*R)), 0 < helmholtzEnergy U z) :
    let v := fun z ↦ log (helmholtzEnergy U z)
    ∃ C : ℝ, ∀ R > (0 : ℝ), let D := ball (0 : ℂ) (2*R)
      let F := fun z ↦ |v z - diskMean v (2*R)| + R * ‖fderiv ℝ v z‖
      IntegrableOn v D ∧ IntegrableOn F D ∧ (∫ z in D, F z) ≤ C*R^2 := by
  have heq : (U ∘ J) ∘ J.symm = U := by ext z; simp
  have hD (x : Plane) := fderiv_limits_of_iteratedFDeriv x
    (fun k hk ↦ (hj {x} isCompact_singleton k hk).tendsto_at (mem_singleton x))
  simpa only [heq] using s.wavelength_log_disk_bounds (U := U ∘ J) hφ
    (hU.comp J.toContinuousLinearEquiv.contDiff)
    (fun x ↦ (hu {x} isCompact_singleton).tendsto_at (mem_singleton x))
    (fun x ↦ (hD x).1) (fun x ↦ (hD x).2) J.symm (heq.symm ▸ hp)

include hφ hU hu hj in
/-- Propositions 6.7 and 6.9 give subpolynomial energy growth and the uniform
disk-energy bound on a circle in each dyadic annulus. -/
theorem complex_energy_growth_and_circles (he : ∀ z, -Laplacian.laplacian U z = U z)
    (hfin : ∀ r : ℝ, ({z | helmholtzEnergy U z = 0} ∩ closedBall 0 r).Finite)
    (hmean : ∀ ε > 0, ∃ B : ℝ, ∀ R ≥ 1,
      diskMean (fun z ↦ log (helmholtzEnergy U z)) R ≤ B + ε * log R) :
    (∀ δ : ℝ, 0 < δ → ∃ B > (0 : ℝ), ∀ z, helmholtzEnergy U z ≤ B*(1+‖z‖)^δ) ∧
    ∃ a : ℝ, 0 ≤ a ∧ ∀ R ≥ 1, ∃ r ∈ Ioo R (2*R), ∀ z : ℂ, ‖z‖ = r →
      helmholtzEnergy U z ≤ a * (∫ w in ball 0 (2*R), helmholtzEnergy U w) / R^2 := by
  obtain ⟨C, hC⟩ := s.complex_wavelength_log_disk_bounds hφ J hU hu hj
    (fun R _ ↦ positive_ae_of_finite_energy_zeros hfin (2*R))
  constructor
  · exact fun _ hδ ↦ s.energy_growth_of_log_disk_estimates hφ J hU he hu
      (fun R _ ↦ hfin (2*R)) (fun _ ↦ rfl)
      (fun R hR ↦ (hC R (zero_lt_one.trans_le hR)).1)
      (fun R hR ↦ (hC R (zero_lt_one.trans_le hR)).2) hmean hδ
  · have hD (x : Plane) := fderiv_limits_of_iteratedFDeriv x
      (fun k hk ↦ (hj {x} isCompact_singleton k hk).tendsto_at (mem_singleton x))
    obtain ⟨A, hA, hc⟩ := s.wavelength_good_circles (U := U ∘ J) hφ
      (hU.comp J.toContinuousLinearEquiv.contDiff)
      (fun x ↦ (hu {x} isCompact_singleton).tendsto_at (mem_singleton x))
      (fun x ↦ (hD x).1) (fun x ↦ (hD x).2) J.symm
    rw [show (U ∘ J) ∘ J.symm = U by ext z; simp] at hc
    exact ⟨A, hA, fun R hR ↦ hc R (zero_lt_one.trans_le hR)⟩

end SphereWavelengthSequence
end CriticalPoint
