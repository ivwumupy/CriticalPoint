module

public import CriticalPoint.Asymptotics.WavelengthSmoothLimit
public import CriticalPoint.Asymptotics.WavelengthDiskOscillation

/-! The normalized Helmholtz limit of §6 from the finite-critical sphere hypothesis. -/

public section
open Filter Set Metric MeasureTheory
open scoped Manifold ContDiff Topology
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
    [CompactSpace M] [T2Space M]

/-- The energy bounds of Proposition 6.4 provide the compactness required in
Proposition 6.5. The unit normalization rules out the zero Helmholtz solution. -/
theorem exists_sphere_helmholtz_limit (g : SmoothMetric M) (hM : IsSphereSurface M)
    (hb : HasFiniteCriticalSequence g) :
    ∃ (s : SphereWavelengthSequence g) (φ : ℕ → ℕ) (U : Plane → ℝ),
      StrictMono φ ∧ ContDiff ℝ ∞ U ∧
      (∀ K : Set Plane, IsCompact K → TendstoUniformlyOn (s.rescaled ∘ φ) U atTop K) ∧
      (∀ K : Set Plane, IsCompact K → ∀ k ≤ 2, TendstoUniformlyOn
        (fun j ↦ iteratedFDeriv ℝ k (s.rescaled (φ j))) (iteratedFDeriv ℝ k U) atTop K) ∧
      (∀ x, -Laplacian.laplacian U x = U x) ∧
      (∫ x in ball (0 : Plane) 1, U x ^ 2 + ‖fderiv ℝ U x‖ ^ 2) = 1 ∧ U ≠ 0 := by
  obtain ⟨s⟩ := exists_sphereWavelengthSequence g hM hb
  obtain ⟨φ, U, hφ, hu, hv, hj, hΔ, he⟩ := s.exists_smooth_helmholtz_limit_of_energy_bound
    (fun n ↦ by
      simpa only [SphereWavelengthSequence.rescaledEnergy, div_eq_inv_mul] using
        s.eventually_rescaledEnergy_le n (Nat.cast_nonneg n))
  refine ⟨s, φ, U, hφ, hu, hv, hj, hΔ, he, ?_⟩
  rintro rfl
  simp at he

end CriticalPoint
