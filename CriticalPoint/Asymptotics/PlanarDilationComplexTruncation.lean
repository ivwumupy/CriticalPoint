module

public import CriticalPoint.Analysis.HelmholtzEnergyDilation
public import CriticalPoint.Asymptotics.PlanarDilationTruncatedEnergy

/-! The truncated Dirichlet estimate of (6.5) on the complex plane. -/

public section
open Real MeasureTheory Filter Set
open scoped Topology ContDiff Manifold
namespace CriticalPoint.SphereWavelengthSequence

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
    [CompactSpace M] [T2Space M] {g : SmoothMetric M} (s : SphereWavelengthSequence g)

/-- The energy of the Riesz gradient on a centered truncation strip, uniformly
in its center and in the dilation radius, in the coordinates of the planar limit. -/
theorem planar_dilation_complex_truncated_energy {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {U : Plane → ℝ} (hU : ContDiff ℝ ∞ U)
    (hu : ∀ x, Tendsto (fun j ↦ s.rescaled (φ j) x) atTop (𝓝 (U x)))
    (hd : ∀ x, Tendsto (fun j ↦ fderiv ℝ (s.rescaled (φ j)) x) atTop (𝓝 (fderiv ℝ U x)))
    (hdd : ∀ x, Tendsto (fun j ↦ fderiv ℝ (fderiv ℝ (s.rescaled (φ j))) x) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ U) x))) (J : ℂ ≃ₗᵢ[ℝ] Plane) :
    ∃ C : ℝ, 0 < C ∧ ∀ R > (0 : ℝ), ∀ m : ℝ, ∀ T > 0,
      let w := fun z : ℂ ↦ log (helmholtzEnergy (U ∘ J) (R • z)) - m
      let H := fun z ↦ (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ w z)
      IntegrableOn (fun z ↦ ‖H z‖ ^ 2) {z | |w z| ≤ T} ∧
        (∫ z in {z | |w z| ≤ T}, ‖H z‖ ^ 2) ≤ C * T := by
  obtain ⟨C,hC,hbound⟩ := s.planar_dilation_truncated_energy hφ hU hu hd hdd
  refine ⟨C,hC,fun R hR m T hT ↦ ?_⟩
  intro w H
  let E := fun x ↦ U x ^ 2 + ‖fderiv ℝ U x‖ ^ 2
  let v := fun x : Plane ↦ log (E (R • x)) - m
  have hn (f : Plane → ℝ) (z : ℂ) : ‖fderiv ℝ (f ∘ J) z‖ = ‖fderiv ℝ f (J z)‖ := by
    change ‖fderiv ℝ (f ∘ J.toContinuousLinearEquiv) z‖ = _
    rw [J.toContinuousLinearEquiv.comp_right_fderiv]
    exact ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ J
  have hw : w = v ∘ J := by
    funext z
    simp only [w,v,E,helmholtzEnergy,Function.comp_apply,hn,J.map_smul]
  have hH (z : ℂ) : ‖H z‖ = ‖fderiv ℝ v (J z)‖ := by
    change ‖(InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ w z)‖ = _
    rw [LinearIsometryEquiv.norm_map, hw, hn]
  let S := {x : Plane | |v x| ≤ T}
  let F := fun x : Plane ↦ ‖fderiv ℝ v x‖ ^ 2
  obtain ⟨hi,hI⟩ := hbound R hR m T hT
  have hm := J.toMeasurableEquiv.measurableEmbedding
  simp only [hH,hw]
  exact ⟨(J.measurePreserving.integrableOn_comp_preimage hm (f := F) (s := S)).mpr hi,
    (J.measurePreserving.setIntegral_preimage_emb hm F S).le.trans hI⟩

end CriticalPoint.SphereWavelengthSequence
