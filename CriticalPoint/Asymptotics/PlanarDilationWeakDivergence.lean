module

public import CriticalPoint.Asymptotics.PlanarDilationWeightedLp
public import CriticalPoint.Analysis.HelmholtzDilationTrace
import CriticalPoint.Analysis.PlanarDilationDivergence
import CriticalPoint.Asymptotics.WavelengthGoodCircles
import Mathlib.Tactic

/-! The distributional divergence of the weighted complementary tensors of Proposition 6.8. -/

public section
open Filter MeasureTheory Metric Set
open scoped Manifold ContDiff Topology
namespace CriticalPoint.SphereWavelengthSequence

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
    [CompactSpace M] [T2Space M] {g : SmoothMetric M} (s : SphereWavelengthSequence g)

/-- Diskwise integration by parts for the actual weighted complementary tensor
of a dilation, including critical points on the support of the test. -/
theorem helmholtzDilation_row_ibp {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {U : Plane → ℝ} (hU : ContDiff ℝ ∞ U)
    (hu : ∀ x, Tendsto (fun j ↦ s.rescaled (φ j) x) atTop (𝓝 (U x)))
    (hd : ∀ x, Tendsto (fun j ↦ fderiv ℝ (s.rescaled (φ j)) x) atTop (𝓝 (fderiv ℝ U x)))
    (hdd : ∀ x, Tendsto (fun j ↦ fderiv ℝ (fderiv ℝ (s.rescaled (φ j))) x) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ U) x))) (J : ℂ ≃ₗᵢ[ℝ] Plane)
    (he : ∀ z, -Laplacian.laplacian (U ∘ J) z = (U ∘ J) z)
    (hp : ∀ᵐ z ∂volume, 0 < helmholtzEnergy (U ∘ J) z)
    {R : ℝ} (hR : 0 < R) (n : ℕ) (i : Fin 2) (ψ : TestFunction (dilationDiskOpen n) ℝ ⊤) :
    let u := helmholtzDilation (U ∘ J) R
    (∫ x, planarWeightedComplementEntry u R i 0 x * fderiv ℝ (ψ : ℂ → ℝ) x 1 +
        planarWeightedComplementEntry u R i 1 x * fderiv ℝ (ψ : ℂ → ℝ) x Complex.I
          ∂dilationDiskMeasure n) = -(∫ x, planarWeightedComplementDiv u R i x * ψ x
          ∂dilationDiskMeasure n) := by
  intro u
  let V := U ∘ J
  have hV : ContDiff ℝ ∞ V := hU.comp J.toContinuousLinearEquiv.contDiff
  have hs : ContDiff ℝ ∞ u := contDiff_const.mul (hV.comp (contDiff_id.const_smul R))
  have hD (r : ℝ) (hr : 0 < r) := (s.complex_dilation_divergence_bounds hφ hU hu hd hdd J he r hr)
  have hDi := integrable_test_mul_planarWeightedComplementDiv u R i
    (fun r hr ↦ ((hD r hr).choose_spec.2 R hR i).1) ψ.continuous ψ.hasCompactSupport
  obtain ⟨C,hC⟩ := s.wavelength_log_disk_bounds hφ hU hu hd hdd J (fun _ _ ↦ ae_restrict_of_ae hp)
  obtain ⟨_,hL⟩ := helmholtzDilation_test_log_gradient hV hp hC (fun _ ↦ R) (fun _ ↦ hR) n ψ
  have h := planarWeightedComplement_ibp hs R i ψ.contDiff ψ.hasCompactSupport hDi (hL 0).1
  let T (j : Fin 2) (x : ℂ) := planarWeightedComplementEntry u R i j x *
    fderiv ℝ (ψ : ℂ → ℝ) x (planarCoordinateAxis j)
  have ht (j : Fin 2) : Integrable (T j) := by
    have hc := (ψ.contDiff.continuous_fderiv (by simp)).clm_apply
      (continuous_const (y := planarCoordinateAxis j))
    have hi := (hc.integrable_of_hasCompactSupport (μ := volume) (ψ.hasCompactSupport.fderiv_apply ℝ _))
    exact hi.bdd_mul (planarWeightedComplementEntry_measurable hs R i j).aestronglyMeasurable
      (.of_forall fun x ↦ planarWeightedComplementEntry_abs_le u R i j x)
  have hout (x : ℂ) (hx : x ∉ (dilationDiskOpen n : Set ℂ)) :
      fderiv ℝ (ψ : ℂ → ℝ) x = 0 := fderiv_of_notMem_tsupport ℝ fun h ↦ hx (ψ.tsupport_subset h)
  change (∫ x in (dilationDiskOpen n : Set ℂ), T 0 x + T 1 x) =
    -(∫ x in (dilationDiskOpen n : Set ℂ), planarWeightedComplementDiv u R i x * ψ x)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := (dilationDiskOpen n : Set ℂ))
    (fun x hx ↦ show T 0 x + T 1 x = 0 by simp [T, hout x hx]),
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx ↦ show planarWeightedComplementDiv u R i x * ψ x = 0 by simp [ψ.zero_on_compl hx]),
    integral_add (ht 0) (ht 1)]
  simpa only [Fin.sum_univ_two, T, mul_comm (ψ _) (planarWeightedComplementDiv u R i _)] using h

end CriticalPoint.SphereWavelengthSequence
