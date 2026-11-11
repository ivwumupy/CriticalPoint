module

public import CriticalPoint.Analysis.PlanarDilationCutoffTests
public import CriticalPoint.Analysis.HelmholtzCriticalSet
public import CriticalPoint.Asymptotics.PlanarDilationLorentzian

/-! Compactly weighted projection tests for the normalized spherical wavelength limit. -/

public section
open Filter Set MeasureTheory Laplacian
open scoped Topology ContDiff Manifold
namespace CriticalPoint.SphereWavelengthSequence

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
    [CompactSpace M] [T2Space M] {g : SmoothMetric M} (s : SphereWavelengthSequence g)

/-- Identity (4.5) holds asymptotically for the gradient projections of the actual
dilations on every fixed disk. -/
theorem planar_dilation_cutoff_tests {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (J : Plane ≃ₗᵢ[ℝ] ℂ) {U : ℂ → ℝ} (hU : ContDiff ℝ ∞ U)
    (hu : ∀ x, Tendsto (fun j ↦ s.rescaled (φ j) x) atTop (𝓝 ((U ∘ J) x)))
    (hd : ∀ x, Tendsto (fun j ↦ fderiv ℝ (s.rescaled (φ j)) x) atTop (𝓝 (fderiv ℝ (U ∘ J) x)))
    (hdd : ∀ x, Tendsto (fun j ↦ fderiv ℝ (fderiv ℝ (s.rescaled (φ j))) x) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ (U ∘ J)) x)))
    (he : ∀ z, -Δ U z = U z) (hne : U ≠ 0) (R : ℕ → ℝ) (hR : ∀ n, 0 < R n)
    (hTop : Tendsto R atTop atTop) (k : ℕ)
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (i : Fin 2) (ψ : TestFunction (dilationDiskOpen k) ℝ ⊤) :
    let u := fun n ↦ helmholtzDilation U (R n)
    let V := fun n x ↦ Real.log ((R n)^2 * u n x^2 + ‖fderiv ℝ (u n) x‖^2)
    let Q := fun n j ↦ planarGradientProjectionEntry (u n) i j
    Tendsto (fun n ↦ (∫ x, ∑ j : Fin 2, f (V n x) * Q n j x *
      fderiv ℝ (ψ : ℂ → ℝ) x (planarCoordinateAxis j) ∂dilationDiskMeasure k) -
      (∫ x, ψ x * (f (V n x) - deriv f (V n x)) *
        ∑ j : Fin 2, Q n j x * fderiv ℝ (V n) x (planarCoordinateAxis j)
        ∂dilationDiskMeasure k)) atTop (𝓝 0) := by
  intro u V Q
  obtain ⟨C, _, hC⟩ := s.planar_dilation_lorentzian_bound_of_pointwise hφ J hU hu hd hdd
  apply planarDilation_cutoff_tests k u R (fun n ↦ contDiff_const.mul (hU.comp
    (contDiff_id.const_smul (R n)))) hR hTop (fun n ↦ helmholtzDilation_equation U hU he (R n))
    (fun n ↦ ae_restrict_of_ae (ae_fderiv_ne_zero_helmholtzDilation U hU he hne (hR n)))
    _ f hf hfc i ψ
  refine ⟨C, ?_⟩
  intro n E V H
  obtain ⟨hi,hb⟩ := hC (R n) (hR n)
  have hnon (x : ℂ) : 0 ≤ H x := by dsimp [H,E]; positivity
  exact ⟨hi.restrict,(setIntegral_le_integral hi (.of_forall hnon)).trans hb⟩

end CriticalPoint.SphereWavelengthSequence
