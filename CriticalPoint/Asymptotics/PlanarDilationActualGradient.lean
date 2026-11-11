module

public import CriticalPoint.Asymptotics.PlanarDilationProjectionTests
public import CriticalPoint.Asymptotics.PlanarDilationComplexGradient
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic

/-! Identification of the scalar and gradient limits of the actual dilated energies
with the mean-centered representatives in Proposition 6.8. -/

public noncomputable section
open Real MeasureTheory Filter Set Metric
open scoped ENNReal ContDiff Topology Manifold
namespace CriticalPoint

/-- At almost every point the true normalized log-energy agrees on a neighborhood
with the centered dilation. In particular its classical differential agrees there. -/
theorem helmholtzDilation_log_agrees_ae {U : ℂ → ℝ} (hU : ContDiff ℝ ∞ U)
    (hp : ∀ᵐ z ∂volume, 0 < helmholtzEnergy U z) {R : ℝ} (hR : 0 < R) :
    let u := helmholtzDilation U R
    let V := fun x ↦ log (R^2 * u x^2 + ‖fderiv ℝ u x‖^2)
    let v := fun z ↦ log (helmholtzEnergy U z)
    let f := fun z : ℂ ↦ v (R • z) - diskMean v R
    ∀ᵐ x ∂volume, V =ᶠ[𝓝 x] f := by
  intro u V v f
  have hc : Continuous (helmholtzEnergy U) :=
    (hU.continuous.pow 2).add ((hU.continuous_fderiv (by simp)).norm.pow 2)
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure ℂ) hR.ne').ae hp] with x hx
  have hpos : ∀ᶠ y in 𝓝 x, 0 < helmholtzEnergy U (R • y) :=
    (hc.comp (continuous_const_smul R)).continuousAt.eventually (lt_mem_nhds hx)
  exact hpos.mono (fun _ hy ↦ log_helmholtzDilation_energy U (hU.differentiable (by simp)) hR hy.ne')

namespace SphereWavelengthSequence
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
    [CompactSpace M] [T2Space M] {g : SmoothMetric M} (s : SphereWavelengthSequence g)

/-- The weak gradient pairings from the scalar extraction also hold for the
actual log-energy that appears in the auxiliary identity. -/
theorem planar_dilation_actual_gradient_limit {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (J : Plane ≃ₗᵢ[ℝ] ℂ) {U : ℂ → ℝ} (hU : ContDiff ℝ ∞ U)
    (hu : ∀ x, Tendsto (fun j ↦ s.rescaled (φ j) x) atTop (𝓝 ((U ∘ J) x)))
    (hd : ∀ x, Tendsto (fun j ↦ fderiv ℝ (s.rescaled (φ j)) x) atTop (𝓝 (fderiv ℝ (U ∘ J) x)))
    (hdd : ∀ x, Tendsto (fun j ↦ fderiv ℝ (fderiv ℝ (s.rescaled (φ j))) x) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ (U ∘ J)) x)))
    (hp : ∀ᵐ z ∂volume, 0 < helmholtzEnergy U z)
    (R : ℕ → ℝ) (hR : ∀ n, 0 < R n) (k : ℕ) (w : ℂ → ℝ) (G : ℂ → ℂ) :
    let μ := dilationDiskMeasure k
    let v := fun z ↦ log (helmholtzEnergy U z)
    let f := fun n (z : ℂ) ↦ v (R n • z) - diskMean v (R n)
    let H := fun n z ↦ (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ (f n) z)
    let u := fun n ↦ helmholtzDilation U (R n)
    let V := fun n x ↦ log ((R n)^2 * u n x^2 + ‖fderiv ℝ (u n) x‖^2)
    Tendsto (fun n ↦ eLpNorm (f n - w) 1 μ) atTop (𝓝 0) →
    (∀ (a : ℂ) (ψ : ℂ → ℝ), MemLp ψ 3 μ →
      Tendsto (fun n ↦ ∫ z, inner ℝ (H n z) a * ψ z ∂μ) atTop
        (𝓝 (∫ z, inner ℝ (G z) a * ψ z ∂μ))) →
    TendstoInMeasure μ V atTop w ∧
    (∃ C : ℝ, ∀ n, eLpNorm (fderiv ℝ (V n)) (3/2) μ ≤ ENNReal.ofReal C) ∧
    ∀ (a : ℂ) (ψ : ℂ → ℝ), MemLp ψ 3 μ →
      Tendsto (fun n ↦ ∫ z, fderiv ℝ (V n) z a * ψ z ∂μ) atTop
        (𝓝 (∫ z, inner ℝ (G z) a * ψ z ∂μ)) := by
  intro μ v f H u V hlim hweak
  have heq n : ∀ᵐ z ∂μ, V n =ᶠ[𝓝 z] f n :=
    ae_restrict_of_ae (helmholtzDilation_log_agrees_ae hU hp (hR n))
  have hfg n : fderiv ℝ (V n) =ᵐ[μ] fderiv ℝ (f n) := (heq n).mono fun _ hz ↦ hz.fderiv_eq
  have he : (U ∘ J) ∘ J.symm = U := by ext z; simp
  obtain ⟨C,_,hb⟩ := s.complex_dilation_gradient_bounds (U := U ∘ J) hφ
    (hU.comp J.toContinuousLinearEquiv.contDiff) hu hd hdd J.symm (k+1) (by positivity)
  rw [he] at hb
  refine ⟨tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero (hlim.congr (fun n ↦ ?_)),
    ⟨C,fun n ↦ ?_⟩,fun a ψ hψ ↦ (hweak a ψ hψ).congr (fun n ↦ ?_)⟩
  · have hval : f n =ᵐ[μ] V n := (heq n).mono fun _ h ↦ h.self_of_nhds.symm
    exact eLpNorm_congr_ae (hval.sub (EventuallyEq.rfl (f := w)))
  · rw [eLpNorm_congr_ae (hfg n)]
    exact (hb _ (hR n)).2.2 (diskMean v (R n))
  · apply integral_congr_ae
    filter_upwards [hfg n] with z hz
    rw [hz]
    simp only [H,InnerProductSpace.toDual_symm_apply]

end SphereWavelengthSequence
end CriticalPoint
