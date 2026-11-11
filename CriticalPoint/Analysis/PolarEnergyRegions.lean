module

public import CriticalPoint.Analysis.PolarEnergyParseval
public import CriticalPoint.Analysis.HankelRadialMode
public import CriticalPoint.Analysis.HelmholtzAngularODE
import Mathlib.Tactic

/-! Regional Dirichlet energy bounds for the raised angular Fourier modes. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Real
open scoped ContDiff Topology

namespace CriticalPoint

/-- Integration of the circular mean against the Hankel measure. -/
theorem integral_circleAverage_hankel {f : ℂ → ℝ} (hf : Integrable f) :
    Integrable (circleAverage f 0) hankelMeasure ∧
    (∫ r, circleAverage f 0 r ∂hankelMeasure) = (2*π)⁻¹ * ∫ z, f z := by
  let a := 2*π
  have ha : a ≠ 0 := (mul_pos zero_lt_two pi_pos).ne'
  have hp := integrable_complex_polar hf
  rw [polarCoord_target, Measure.volume_eq_prod] at hp
  have hprod := hp
  rw [IntegrableOn, ← Measure.prod_restrict] at hprod
  have hw := hprod.integral_prod_left
  have heval (r : ℝ) : (∫ θ in Ioo (-π) π, r * f (Complex.polarCoord.symm (r, θ))) =
      r * (a * circleAverage f 0 r) := by
    rw [integral_const_mul, integral_angle_eq_circleAverage]
  have hw' : Integrable (fun r ↦ r * (a * circleAverage f 0 r))
      (volume.restrict (Ioi 0)) := by simpa only [heval] using hw
  have hn : (fun r : ℝ ↦ (ENNReal.ofReal r).toReal • circleAverage f 0 r) =ᵐ[
      volume.restrict (Ioi 0)] fun r ↦ a⁻¹ * (r * (a * circleAverage f 0 r)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [ENNReal.toReal_ofReal (le_of_lt hr), smul_eq_mul]
    field_simp
  constructor
  · rw [hankelMeasure, integrable_withDensity_iff_integrable_smul' ENNReal.measurable_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    exact (hw'.const_mul a⁻¹).congr hn.symm
  · rw [hankelMeasure, integral_withDensity_eq_integral_toReal_smul ENNReal.measurable_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), integral_congr_ae hn, integral_const_mul]
    congr 1
    rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod]
    simp only [smul_eq_mul, setIntegral_prod _ hp, heval]

private theorem regional_average {f : ℂ → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (hf : IntegrableOn f ((norm : ℂ → ℝ) ⁻¹' s)) :
    IntegrableOn (circleAverage f 0) s hankelMeasure ∧
    (∫ r in s, circleAverage f 0 r ∂hankelMeasure) =
      (2*π)⁻¹ * ∫ z in (norm : ℂ → ℝ) ⁻¹' s, f z := by
  let F := ((norm : ℂ → ℝ) ⁻¹' s).indicator f
  have hm := hs.preimage (measurable_norm (α := ℂ))
  have hi := integral_circleAverage_hankel ((integrable_indicator_iff hm).mpr hf)
  have hr : ∀ᵐ r ∂hankelMeasure, 0 < r :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)
  have h : circleAverage F 0 =ᵐ[hankelMeasure] s.indicator (circleAverage f 0) := by
    filter_upwards [hr] with r hr
    have hn (θ : ℝ) : ‖circleMap (0 : ℂ) r θ‖ = r := by simp [abs_of_pos hr]
    by_cases hmem : r ∈ s
    · simp only [indicator_of_mem hmem]
      have he (θ : ℝ) : F (circleMap 0 r θ) = f (circleMap 0 r θ) :=
        indicator_of_mem (by simpa only [mem_preimage, hn] using hmem) _
      simp only [circleAverage, he]
    · rw [indicator_of_notMem hmem]
      have he (θ : ℝ) : F (circleMap 0 r θ) = 0 :=
        indicator_of_notMem (by simpa only [mem_preimage, hn] using hmem) _
      simp only [circleAverage, he, intervalIntegral.integral_zero, smul_zero]
  exact ⟨(integrable_indicator_iff hs).mp (hi.1.congr h),
    by rw [← integral_indicator hs, ← integral_congr_ae h, hi.2, integral_indicator hm]⟩

/-- The radial derivative with angular multiplier occurring in Proposition 7.5. -/
def polarEnergyMode (E : ℂ → ℝ) (k : ℤ) (r : ℝ) : ℂ :=
  deriv (polarFourierCoeff E k) r - (k : ℂ)/r * polarFourierCoeff E k r

private theorem measurable_mode {E : ℂ → ℝ} (hE : ContDiff ℝ ∞ E) (k : ℤ) :
    Measurable (polarEnergyMode E k) := by
  have h : ContDiff ℝ ∞ (polarFourierCoeff E k) := angularFourierMode_contDiff hE k
  exact (h.continuous_deriv (by simp)).measurable.sub
    ((measurable_const.div Complex.measurable_ofReal).mul h.continuous.measurable)

/-- Every finite family of distinct angular modes is bounded by the Dirichlet
energy on the region with the prescribed radii. -/
theorem integral_polarEnergyMode_finset_le {E : ℂ → ℝ} (hE : ContDiff ℝ ∞ E)
    {s : Set ℝ} (hs : MeasurableSet s)
    (hI : IntegrableOn (fun z ↦ ‖fderiv ℝ E z‖^2) ((norm : ℂ → ℝ) ⁻¹' s))
    (T : Finset ℤ) :
    IntegrableOn (fun r ↦ ∑ k ∈ T, ‖polarEnergyMode E k r‖^2) s hankelMeasure ∧
    (∫ r in s, ∑ k ∈ T, ‖polarEnergyMode E k r‖^2 ∂hankelMeasure) ≤
      (2*π)⁻¹ * ∫ z in (norm : ℂ → ℝ) ⁻¹' s, ‖fderiv ℝ E z‖^2 := by
  let G := fun z ↦ ‖fderiv ℝ E z‖^2
  have hAv := regional_average hs hI
  have hr : ∀ᵐ r ∂hankelMeasure, 0 < r :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)
  have hle : ∀ᵐ r ∂hankelMeasure.restrict s,
      ∑ k ∈ T, ‖polarEnergyMode E k r‖^2 ≤ circleAverage G 0 r := by
    filter_upwards [ae_restrict_of_ae hr] with r hr
    have h := polar_energy_parseval E (hE.of_le (by simp)) r hr
    exact (h.summable.sum_le_tsum T (fun _ _ ↦ sq_nonneg _)).trans_eq h.tsum_eq
  have hm : Measurable (fun r ↦ ∑ k ∈ T, ‖polarEnergyMode E k r‖^2) :=
    Finset.measurable_sum _ fun k _ ↦ (measurable_mode hE k).norm.pow_const _
  have hi := hAv.1.mono' hm.aestronglyMeasurable (hle.mono fun r hh ↦ by
    rwa [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)])
  exact ⟨hi, (integral_mono_ae hi hAv.1 hle).trans_eq hAv.2⟩

/-- The raised mode lies in radial L² wherever the Dirichlet energy is finite. -/
theorem memLp_polarEnergyMode_restrict {E : ℂ → ℝ} (hE : ContDiff ℝ ∞ E)
    {s : Set ℝ} (hs : MeasurableSet s)
    (hI : IntegrableOn (fun z ↦ ‖fderiv ℝ E z‖^2) ((norm : ℂ → ℝ) ⁻¹' s)) (k : ℤ) :
    MemLp (polarEnergyMode E k) 2 (hankelMeasure.restrict s) := by
  apply (memLp_two_iff_integrable_sq_norm (measurable_mode hE k).aestronglyMeasurable).mpr
  change IntegrableOn (fun r ↦ ‖polarEnergyMode E k r‖^2) s hankelMeasure
  simpa only [Finset.sum_singleton] using (integral_polarEnergyMode_finset_le hE hs hI {k}).1

/-- The shifted indices `m + j - 4` in the Hankel coefficient identity retain
the same Dirichlet bound for every fixed column. -/
theorem integral_shifted_polarEnergyMode_le {E : ℂ → ℝ} (hE : ContDiff ℝ ∞ E)
    {s : Set ℝ} (hs : MeasurableSet s)
    (hI : IntegrableOn (fun z ↦ ‖fderiv ℝ E z‖^2) ((norm : ℂ → ℝ) ⁻¹' s))
    (T : Finset ℤ) (j : ℤ) :
    (∫ r in s, ∑ m ∈ T, ‖polarEnergyMode E (m+j-4) r‖^2 ∂hankelMeasure) ≤
      (2*π)⁻¹ * ∫ z in (norm : ℂ → ℝ) ⁻¹' s, ‖fderiv ℝ E z‖^2 := by
  let e : ℤ ↪ ℤ := ⟨fun m ↦ m+j-4, fun _ _ h ↦ by dsimp at h; omega⟩
  have he (m : ℤ) : e m = m+j-4 := rfl
  simpa only [Finset.sum_map, he] using
    (integral_polarEnergyMode_finset_le hE hs hI (T.map e)).2

end CriticalPoint
