module

public import CriticalPoint.Analysis.PlanarDilationDivCurl
public import CriticalPoint.Asymptotics.PlanarDilationWeakDivergence
public import CriticalPoint.Analysis.HelmholtzCriticalSet
public import CriticalPoint.Asymptotics.WavelengthGoodCircles
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic

/-! The projection identity for the planar dilation limit in Proposition 6.8. -/

public section
open Filter MeasureTheory Metric Set
open scoped ENNReal Topology Manifold ContDiff
namespace CriticalPoint

private theorem abs_integral_threeHalves_bound (μ : Measure ℂ) [IsFiniteMeasure μ]
    (B : ℝ) : ∃ K : ℝ, ∀ {d : ℂ → ℝ}, MemLp d (3/2) μ →
      eLpNorm d (3/2) μ ≤ ENNReal.ofReal B → (∫ x, |d x| ∂μ) ≤ K := by
  let p : ℝ≥0∞ := 3/2
  let e := 1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal
  let C := ENNReal.ofReal B * μ univ ^ e
  have hp : (1 : ℝ≥0∞) ≤ p := by
    change 1 ≤ 3 / 2
    rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]
    norm_num
  have he : 0 ≤ e := by norm_num [e, p, ENNReal.toReal_div]
  have hc : C ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg he (measure_ne_top μ _))
  refine ⟨C.toReal, fun {d} hd hdb ↦ ?_⟩
  have h := (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hd.aestronglyMeasurable).trans
    (mul_le_mul_left hdb _)
  have ht := ENNReal.toReal_mono hc h
  simpa only [toReal_eLpNorm, lpNorm_one_eq_integral_norm hd.aestronglyMeasurable,
    Real.norm_eq_abs] using ht

namespace SphereWavelengthSequence

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
    [CompactSpace M] [T2Space M] {g : SmoothMetric M} (s : SphereWavelengthSequence g)

/-- The limiting normalized complementary tensor determines an orthogonal
rank-one projection on each dilation disk, as in Proposition 6.8. -/
theorem helmholtzDilation_projection_ae {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {U : Plane → ℝ} (hU : ContDiff ℝ ∞ U)
    (hu : ∀ x, Tendsto (fun j ↦ s.rescaled (φ j) x) atTop (𝓝 (U x)))
    (hd : ∀ x, Tendsto (fun j ↦ fderiv ℝ (s.rescaled (φ j)) x) atTop (𝓝 (fderiv ℝ U x)))
    (hdd : ∀ x, Tendsto (fun j ↦ fderiv ℝ (fderiv ℝ (s.rescaled (φ j))) x) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ U) x))) (J : ℂ ≃ₗᵢ[ℝ] Plane)
    (he : ∀ z, -Laplacian.laplacian (U ∘ J) z = (U ∘ J) z) (hn : U ∘ J ≠ 0)
    (R : ℕ → ℝ) (hR : ∀ k, 0 < R k) (hTop : Tendsto R atTop atTop)
    (n : ℕ) (A : Fin 2 → Fin 2 → Lp ℝ 2 (dilationDiskMeasure n))
    (hA : ∀ i j (ψ : Lp ℝ 2 (dilationDiskMeasure n)), Tendsto (fun l ↦
      ∫ z, planarWeightedComplementEntry (helmholtzDilation (U ∘ J) (R l)) (R l) i j z *
        ψ z ∂dilationDiskMeasure n) atTop (𝓝 (∫ z, A i j z * ψ z ∂dilationDiskMeasure n))) :
    ∀ᵐ z ∂dilationDiskMeasure n, let Q : Matrix (Fin 2) (Fin 2) ℝ :=
        1 - (Real.pi/2) • (show Matrix (Fin 2) (Fin 2) ℝ from fun i j ↦ A i j z)
      Q.IsSymm ∧ Q.trace = 1 ∧ Q * Q = Q := by
  let V := U ∘ J
  let u := fun l ↦ helmholtzDilation V (R l)
  have hV : ContDiff ℝ ∞ V := hU.comp J.toContinuousLinearEquiv.contDiff
  have hreg (k : ℕ) : ContDiff ℝ ∞ (u k) :=
    contDiff_const.mul (hV.comp (contDiff_id.const_smul (R k)))
  have hp : ∀ᵐ z ∂volume, 0 < helmholtzEnergy V z := by
    filter_upwards [ae_fderiv_ne_zero_of_helmholtz V hV he hn] with z hz
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr hz))
  obtain ⟨C, hC⟩ := s.wavelength_log_disk_bounds hφ hU hu hd hdd J
    (fun _ _ ↦ ae_restrict_of_ae hp)
  apply planarDilation_projection_ae n A (planarWeightedComplement_weak_limit_equations n u R A hA).1
    (helmholtzDilation_trace_ae hV he hp hC R hR hTop n A hA)
  let : IsFiniteMeasure (dilationDiskMeasure n) := ⟨by
    simpa only [dilationDiskMeasure, Measure.restrict_apply_univ] using
      (measure_ball_lt_top (μ := (volume : Measure ℂ)) (x := 0) (r := (n : ℝ) + 1))⟩
  have hp' : (1 : ℝ≥0∞) ≤ 3/2 := by
    rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]
    norm_num
  obtain ⟨B,_,hB⟩ := s.complex_dilation_divergence_bounds hφ hU hu hd hdd J he
    ((n : ℝ) + 1) (by positivity)
  let d := fun (i : Fin 2) (k : ℕ) ↦ planarWeightedComplementDiv (u k) (R k) i
  have hb (i : Fin 2) (k : ℕ) : MemLp (d i k) (3/2) (dilationDiskMeasure n) ∧
      eLpNorm (d i k) (3/2) (dilationDiskMeasure n) ≤ ENNReal.ofReal B := hB _ (hR k) i
  obtain ⟨K,hK⟩ := abs_integral_threeHalves_bound (dilationDiskMeasure n) B
  exact planarDilation_det_ae_of_divergence_bound n u R hreg A hA d
    (fun i k ↦ (hb i k).1.integrable hp') (fun i k ↦ hK (hb i k).1 (hb i k).2)
    (fun i k ψ ↦ s.helmholtzDilation_row_ibp hφ hU hu hd hdd J he hp (hR k) n i ψ)

end SphereWavelengthSequence
end CriticalPoint
