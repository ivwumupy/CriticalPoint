module

public import CriticalPoint.Asymptotics.SphereWavelengthSequence
public import CriticalPoint.Analysis.PlaneFourierBesselAsymptotic

/-! The contradiction between Proposition 7.10 and the peaks of a wavelength limit. -/

public section
open Complex Set Filter
open scoped Manifold ContDiff Topology
namespace CriticalPoint.SphereWavelengthSequence

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
    {g : SmoothMetric M} (s : SphereWavelengthSequence g)

/-- The nonzero Fourier–Bessel coefficients of a locally uniform wavelength limit
cannot satisfy the square-tail estimate of Proposition 7.10. -/
theorem false_of_bessel_coefficient_decay {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {U : Plane → ℝ} (hU : Continuous U)
    (hlim : ∀ K : Set Plane, IsCompact K → TendstoUniformlyOn (s.rescaled ∘ φ) U atTop K)
    (c : ℤ → ℂ) (hn : c ≠ 0) (hs : ∀ m, c (-m) = (-1 : ℂ)^m * star (c m))
    (hexp : ∀ r : ℝ, 0 < r → ∀ z : Circle,
      HasSum (fun m : ℤ ↦ c m * besselJ m r * (z : ℂ)^m)
        (U (r • Complex.orthonormalBasisOneI.repr (z : ℂ)) : ℂ))
    {C : ℝ} (hC : 0 ≤ C) (htail : ∀ R : ℝ, 1 ≤ R → ∀ T : Finset ℤ,
      (∀ m ∈ T, R < |(m : ℝ)|) → ∑ m ∈ T, ‖c m‖ ^ 2 ≤ C * R ^ (-(3/2) : ℝ)) : False := by
  obtain ⟨A, ψ, hA, hne, hψ, hasym⟩ := plane_cosine_asymptotic_of_bessel_tail U c hn hs
    hexp hC htail
  exact s.false_of_radial_asymptotic hφ hU hlim A ψ hA hne hψ hasym

end CriticalPoint.SphereWavelengthSequence
