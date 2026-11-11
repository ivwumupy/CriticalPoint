module

public import CriticalPoint.Analysis.FejerLocalHankelPairing
public import CriticalPoint.Analysis.CompactEnergyJets
public import CriticalPoint.Analysis.SymmetricBesselTruncation
public import CriticalPoint.Analysis.SmoothHelmholtzExpansion
import Mathlib.Tactic

/-! Compact-disk convergence of the sharp angular truncations in (7.6). -/

public noncomputable section
open Complex Filter MeasureTheory Metric Set
open scoped ContDiff Topology

namespace CriticalPoint

private theorem real_jet_convergence {ι : Type*} {l : Filter ι} {K : Set ℂ}
    {V : ι → ℂ → ℂ} {U : ℂ → ℝ} (hV : ∀ i, ContDiff ℝ ∞ (V i))
    (hU : ContDiff ℝ ∞ U) (n : ℕ)
    (hj : TendstoUniformlyOn (fun i ↦ iteratedFDeriv ℝ n (V i))
      (iteratedFDeriv ℝ n (fun x ↦ (U x : ℂ))) l K) :
    TendstoUniformlyOn (fun i ↦ iteratedFDeriv ℝ n (reCLM ∘ V i))
      (iteratedFDeriv ℝ n U) l K := by
  let L := ContinuousLinearMap.compContinuousMultilinearMapL ℝ
    (fun _ : Fin n ↦ ℂ) ℂ ℝ reCLM
  have hc := L.uniformContinuous.comp_tendstoUniformlyOn hj
  apply (hc.congr_right (fun x _ ↦ ?_)).congr
  · filter_upwards [] with i x _
    exact (reCLM.iteratedFDeriv_comp_left (hV i).contDiffAt (i := n) (by simp)).symm
  · have h := reCLM.iteratedFDeriv_comp_left (x := x)
      (ofRealCLM.contDiff.comp hU).contDiffAt (i := n) (by simp)
    exact h.symm

/-- On each closed disk the sharp symmetric truncations recover the radial
pairing. The estimate uses the uniform convergence of the first two spatial jets. -/
theorem tendsto_symmetric_local_radialRecoveryIntegral {U : ℂ → ℝ} (hU : ContDiff ℝ ∞ U)
    {c : ℤ → ℂ} (hc : ∀ m r, 0 ≤ r → angularFourierMode U m r = c m * besselJ m r)
    (hs : ∀ m, c (-m) = (-1 : ℂ)^m * star (c m)) (m j : ℤ) (R : ℝ) :
    let k := m+j-4
    Tendsto (fun S : Finset ℤ ↦ ∫ r in Iic R, radialRecoveryIntegrand
      (finitePolarEnergyCoeff (symmetricBesselSupport S) c k) m j r ∂hankelMeasure) atTop
      (𝓝 (∫ r in Iic R, radialRecoveryIntegrand (polarFourierCoeff (helmholtzEnergy U) k)
        m j r ∂hankelMeasure)) := by
  intro k
  let K := closedBall (0 : ℂ) R
  let V (S : Finset ℤ) := ∑ m ∈ symmetricBesselSupport S, spatialBesselMode c m
  have hcx : ContDiff ℝ ∞ (fun x ↦ (U x : ℂ)) := ofRealCLM.contDiff.comp hU
  have hmode := angularProjector_eq_spatialBesselMode U c (fun r hr z hz ↦
    (hasSum_circle_fourier_modes U (hU.of_le (by simp)) r hz).congr_fun
      (fun p ↦ congrArg (· * z^p) (hc p r hr).symm))
  have hV (S : Finset ℤ) : ContDiff ℝ ∞ (V S) := by
    rw [show V S = fun x ↦ ∑ m ∈ symmetricBesselSupport S, spatialBesselMode c m x by
      funext x; simp [V]]
    apply ContDiff.sum
    intro p _
    rw [← hmode]
    exact angularProjector_contDiff hcx p
  let W (S : Finset ℤ) := reCLM ∘ V S
  have hW (S : Finset ℤ) : ContDiff ℝ ∞ (W S) := reCLM.contDiff.comp (hV S)
  have hj (n : ℕ) : TendstoUniformlyOn (fun S ↦ iteratedFDeriv ℝ n (W S))
      (iteratedFDeriv ℝ n U) atTop K := by
    apply real_jet_convergence hV hU n
    have hu := tendstoUniformlyOn_angularProjector_jets _ hcx K (isCompact_closedBall ..) n
    simp only [hmode] at hu
    intro d hd
    exact tendsto_symmetricBesselSupport.eventually (hu d hd)
  have hD := tendstoUniformlyOn_fderiv_helmholtzEnergy_of_jets hW hU
    (isCompact_closedBall (0 : ℂ) R) (fun n _ ↦ hj n)
  have hL := tendsto_local_radialRecoveryIntegral (fun S ↦ helmholtzEnergy (W S))
    (helmholtzEnergy U) (fun S ↦ contDiff_helmholtzEnergy (hW S)) (contDiff_helmholtzEnergy hU)
    m j R hD
  apply hL.congr
  intro S
  apply integral_congr_ae
  have hpos : ∀ᵐ r ∂hankelMeasure, 0 < r :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [ae_restrict_of_ae hpos] with r hr
  have he (t : ℝ) (ht : 0 < t) :
      finitePolarEnergyCoeff (symmetricBesselSupport S) c k t =
      polarFourierCoeff (helmholtzEnergy (W S)) k t :=
    finitePolarEnergyCoeff_eq_helmholtz_mode _ c ((hW S).differentiable (by simp))
      (fun a ha θ ↦ finitePolarBesselField_eq_real_symmetric_sum c hs S ha θ) k ht
  have hn : finitePolarEnergyCoeff (symmetricBesselSupport S) c k =ᶠ[𝓝 r]
      polarFourierCoeff (helmholtzEnergy (W S)) k :=
    (lt_mem_nhds hr).mono (fun x hx ↦ he x hx)
  simp only [radialRecoveryIntegrand, hn.deriv_eq, he r hr]
  rfl

end CriticalPoint
