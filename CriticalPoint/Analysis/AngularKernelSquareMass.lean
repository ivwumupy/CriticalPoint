module

public import CriticalPoint.Analysis.HankelCoefficientPairing
import Mathlib.Tactic

/-! The two radial square-mass estimates for the kernels in Proposition 7.10. -/

public noncomputable section
open MeasureTheory Set Filter Complex
open scoped ENNReal
namespace CriticalPoint

private theorem positive_interval_mass (f : ℝ → ℝ) (R : ℝ) :
    (∫ r in Ioc 0 R, f r ∂hankelMeasure) = ∫ r in Ioc 0 R, f r * r := by
  rw [hankelMeasure, setIntegral_withDensity_eq_setIntegral_toReal_smul
    ENNReal.measurable_ofReal (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) _
    measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (show Ioc (0 : ℝ) R ⊆ Ioi 0 from fun _ h ↦ h.1)]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  simp only [ENNReal.toReal_ofReal hr.1.le, smul_eq_mul, mul_comm]

private theorem radial_norm_square {f : ℝ → ℂ} (hf : MemLp f 2 hankelMeasure) :
    (∫ r, ‖f r‖^2 ∂hankelMeasure) = (eLpNorm f 2 hankelMeasure).toReal^2 := by
  trans ‖hf.toLp f‖ ^ 2
  swap
  · rw [Lp.norm_toLp]
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

/-- By Plancherel, the global radial square integral of every angular kernel is
bounded by the integral of `ρ³` over `(0,2]`. -/
theorem angularRecoveryKernel_square_mass (m j : ℤ) :
    (∫ r, ‖angularRecoveryKernel m j r‖^2 ∂hankelMeasure) ≤ 4 := by
  let S := Ioc (0 : ℝ) 2
  let f := S.indicator (angularKernelProfile (m-j))
  let : IsLocallyFiniteMeasure hankelMeasure :=
    IsLocallyFiniteMeasure.withDensity_ofReal (μ := (volume : Measure ℝ).restrict (Ioi 0))
      (f := id) continuous_id
  have hS : hankelMeasure S ≠ ∞ := ne_top_of_le_ne_top
    (isCompact_Icc (a := (0:ℝ)) (b := 2)).measure_lt_top.ne (measure_mono Ioc_subset_Icc_self)
  have hcont : Continuous (angularKernelProfile (m-j)) := by unfold angularKernelProfile; fun_prop
  have hprofile (r : ℝ) (hr : r ∈ S) : ‖angularKernelProfile (m-j) r‖ ≤ r := by
    simp only [angularKernelProfile, norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hr.1.le]
    exact mul_le_of_le_one_right hr.1.le (Real.abs_cos_le_one _)
  have hf (p : ℝ≥0∞) : MemLp f p hankelMeasure := by
    apply (memLp_indicator_const p measurableSet_Ioc.nullMeasurableSet (2 : ℝ)
      (Or.inr hS)).mono ((hcont.measurable.indicator measurableSet_Ioc).aestronglyMeasurable)
    filter_upwards [] with r
    by_cases hr : r ∈ Ioc (0 : ℝ) 2
    · simpa only [indicator_of_mem hr, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
        using (hprofile r hr).trans hr.2
    · simp only [indicator_of_notMem hr, norm_zero, le_refl]
  have hp := hankelTransform_plancherel (m+j-3) (memLp_one_iff_integrable.mp (hf 1)) (hf 2)
  change (∫ r, ‖hankelTransform (m+j-3) f r‖^2 ∂hankelMeasure) ≤ 4
  rw [radial_norm_square hp.1, hp.2, ← radial_norm_square (hf 2)]
  have hind : (fun r ↦ ‖f r‖^2) = S.indicator (fun r ↦ ‖angularKernelProfile (m-j) r‖^2) := by
    funext r
    by_cases hr : r ∈ S <;> simp [f, hr]
  rw [hind, integral_indicator measurableSet_Ioc, positive_interval_mass]
  calc
    _ ≤ ∫ r in Ioc (0:ℝ) 2, r^3 := by
      apply integral_mono_of_nonneg
      · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with r hr
        exact mul_nonneg (sq_nonneg _) hr.1.le
      · exact ((continuous_id.pow 3).continuousOn.integrableOn_compact
          (isCompact_Icc (a := (0 : ℝ)) (b := 2))).mono_set Ioc_subset_Icc_self
      · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with r hr
        simpa only [pow_succ r 2] using mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (hprofile r hr) 2) hr.1.le
    _ = 4 := by
      rw [← intervalIntegral.integral_of_le (by norm_num), integral_pow]
      norm_num

/-- The kernel hypotheses for the radial split at `M/8`. The exterior bound is
uniform in both indices, and the inner threshold can depend on the column. -/
theorem angularRecoveryKernel_tail_bounds (j : ℤ) :
    ∃ (N : ℕ) (A A' : ℝ), 8 ≤ N ∧ 0 ≤ A ∧ 0 ≤ A' ∧
      (∀ M : ℝ, N ≤ M → ∀ m : ℤ, M < |(m:ℝ)| →
        (∫ r in Ioc 0 (M/8), ‖angularRecoveryKernel m j r‖^2 ∂hankelMeasure) ≤
          A * (M/8)^2 / M^4) ∧
      ∀ R : ℝ, 1 ≤ R → ∀ m, (∫ r in (Ioc 0 R)ᶜ,
        ‖angularRecoveryKernel m j r‖^2 ∂hankelMeasure) ≤ A' := by
  obtain ⟨N, hN⟩ := exists_nat_ge (max 8 (2 * |(j:ℝ) - 3|))
  have h8 : (8 : ℝ) ≤ N := (le_max_left ..).trans hN
  refine ⟨N, (16*Real.pi*400)^2, 4, by exact_mod_cast h8, sq_nonneg _, by norm_num, ?_, ?_⟩
  · intro M hM m hm
    have hp : 0 < M := by linarith
    rw [positive_interval_mass]
    exact angularRecoveryKernel_inner_le hp ((le_max_right ..).trans (hN.trans hM))
      hm (by positivity) le_rfl
  · intro R _ m
    exact (setIntegral_le_integral ((memLp_angularRecoveryKernel m j).integrable_norm_pow
      (by norm_num)) (.of_forall fun _ ↦ sq_nonneg _)).trans (angularRecoveryKernel_square_mass m j)

end CriticalPoint
