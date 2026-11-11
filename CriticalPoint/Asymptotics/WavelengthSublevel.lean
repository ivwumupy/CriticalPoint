module

public import CriticalPoint.Asymptotics.WavelengthLimitWeights
public import CriticalPoint.Asymptotics.WavelengthEnergyJets
public import CriticalPoint.Analysis.HelmholtzInteriorGradient
import Mathlib.Tactic

/-! The energy-sublevel bound (7.1) in the coordinates of the radial transform. -/

public section
open Filter Set MeasureTheory
open scoped Topology ContDiff Manifold
namespace CriticalPoint.SphereWavelengthSequence

theorem norm_fderiv_in_complex_coordinates (J : Plane ≃ₗᵢ[ℝ] ℂ) (f : ℂ → ℝ) (x : Plane) :
    ‖fderiv ℝ (f ∘ J) x‖ = ‖fderiv ℝ f (J x)‖ := by
  change ‖fderiv ℝ (f ∘ J.toContinuousLinearEquiv) x‖ = _
  rw [J.toContinuousLinearEquiv.comp_right_fderiv]
  exact ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ J

/-- The normalized wavelength limit satisfies (7.1) at every positive energy level. -/
theorem complex_energy_sublevel_bound
    {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
    [CompactSpace M] [T2Space M] {g : SmoothMetric M} (s : SphereWavelengthSequence g)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (J : Plane ≃ₗᵢ[ℝ] ℂ) {U : ℂ → ℝ}
    (hU : ContDiff ℝ ∞ U)
    (hu : ∀ K : Set Plane, IsCompact K → TendstoUniformlyOn (s.rescaled ∘ φ) (U ∘ J) atTop K)
    (hj : ∀ K : Set Plane, IsCompact K → ∀ k ≤ 2, TendstoUniformlyOn
      (fun j ↦ iteratedFDeriv ℝ k (s.rescaled (φ j))) (iteratedFDeriv ℝ k (U ∘ J)) atTop K) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ b > 0, IntegrableOn (fun z ↦ ‖fderiv ℝ (helmholtzEnergy U) z‖^2)
      {z | helmholtzEnergy U z ≤ b} ∧
      (∫ z in {z | helmholtzEnergy U z ≤ b}, ‖fderiv ℝ (helmholtzEnergy U) z‖^2) ≤ K*(b^2/2) := by
  have hD (x : Plane) := fderiv_limits_of_iteratedFDeriv x
    (fun k hk ↦ (hj {x} isCompact_singleton k hk).tendsto_at (mem_singleton x))
  obtain ⟨K, hK, _, hsub⟩ := s.exists_weighted_energy_limit (U := U ∘ J) hφ
    (hU.comp J.toContinuousLinearEquiv.contDiff)
    (fun x ↦ (hu {x} isCompact_singleton).tendsto_at (mem_singleton x))
    (fun x ↦ (hD x).1) (fun x ↦ (hD x).2)
  let E := helmholtzEnergy U
  have e : (fun x ↦ (U ∘ J) x^2 + ‖fderiv ℝ (U ∘ J) x‖^2) = E ∘ J := by
    funext x
    rw [norm_fderiv_in_complex_coordinates]
    rfl
  refine ⟨K, hK, fun b hb ↦ ?_⟩
  obtain ⟨hi, hI⟩ := hsub b hb
  rw [e] at hi hI
  simp only [norm_fderiv_in_complex_coordinates] at hi hI
  let F := fun z ↦ ‖fderiv ℝ E z‖^2
  let S := {z | E z ≤ b}
  have hm := J.toMeasurableEquiv.measurableEmbedding
  refine ⟨(J.measurePreserving.integrableOn_comp_preimage hm (f := F) (s := S)).mp hi, ?_⟩
  rwa [← J.measurePreserving.setIntegral_preimage_emb hm F S]

end CriticalPoint.SphereWavelengthSequence
