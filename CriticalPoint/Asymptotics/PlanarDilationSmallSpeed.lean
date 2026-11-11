module

public import CriticalPoint.Analysis.PlanarDilationSmallSpeed
public import CriticalPoint.Analysis.HelmholtzDilationTrace
public import CriticalPoint.Analysis.HelmholtzCriticalSet
public import CriticalPoint.Asymptotics.WavelengthPolynomialGrowth

/-! The small-speed estimate for dilations of the complex wavelength limit in Proposition 6.8. -/

public section
open Filter MeasureTheory Set Real
open scoped Topology ContDiff Manifold
namespace CriticalPoint.SphereWavelengthSequence

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
    [CompactSpace M] [T2Space M] {g : SmoothMetric M} (s : SphereWavelengthSequence g)

/-- On each fixed disk a sufficiently small speed ratio has arbitrarily
small area along the dilations of the nonzero limit. -/
theorem planar_dilation_small_speed {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (J : Plane ≃ₗᵢ[ℝ] ℂ) {U : ℂ → ℝ} (hU : ContDiff ℝ ∞ U)
    (he : ∀ z, -Laplacian.laplacian U z = U z) (hn : U ≠ 0)
    (hu : ∀ K : Set Plane, IsCompact K → TendstoUniformlyOn (s.rescaled ∘ φ) (U ∘ J) atTop K)
    (hj : ∀ K : Set Plane, IsCompact K → ∀ k ≤ 2, TendstoUniformlyOn
      (fun j ↦ iteratedFDeriv ℝ k (s.rescaled (φ j))) (iteratedFDeriv ℝ k (U ∘ J)) atTop K)
    (R : ℕ → ℝ) (hR : ∀ j, 0 < R j) (hTop : Tendsto R atTop atTop) (n : ℕ) :
    let u := fun l ↦ helmholtzDilation U (R l)
    ∀ η > 0, ∃ δ > 0, ∀ᶠ l in atTop, (dilationDiskMeasure n).real
      {z | ‖fderiv ℝ (u l) z‖ / sqrt ((R l)^2*(u l z)^2 + ‖fderiv ℝ (u l) z‖^2) < δ} < η := by
  intro u
  have hp : ∀ᵐ z ∂volume, 0 < helmholtzEnergy U z := by
    filter_upwards [ae_fderiv_ne_zero_of_helmholtz U hU he hn] with z hz
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr hz))
  obtain ⟨C,hC⟩ := s.complex_wavelength_log_disk_bounds hφ J hU hu hj
    (fun _ _ ↦ ae_restrict_of_ae hp)
  apply planarHelmholtz_small_speed n u R
    (fun l ↦ contDiff_const.mul (hU.comp (contDiff_id.const_smul (R l)))) hR hTop
    (fun l ↦ helmholtzDilation_equation U hU he (R l)) _
    (helmholtzDilation_test_log_gradient hU hp hC R hR (n+1))
  intro l
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure ℂ) (hR l).ne').ae hp]
    with z hz
  change 0 < (R l)^2 * helmholtzDilation U (R l) z ^2 +
    ‖fderiv ℝ (helmholtzDilation U (R l)) z‖^2
  rw [helmholtzDilation_energy U (hU.differentiable (by simp)) (hR l)]
  exact mul_pos (exp_pos _) hz

end CriticalPoint.SphereWavelengthSequence
