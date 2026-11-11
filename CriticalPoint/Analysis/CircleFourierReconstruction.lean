module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic

/-! Angular Fourier reconstruction on each circle in Lemma A.10. -/

public noncomputable section
open Complex Real Set Filter MeasureTheory
open scoped ContDiff Topology
namespace CriticalPoint

private abbrev mode := fourierCoeffOn Real.two_pi_pos (E := ℂ)

private theorem summable_modes_of_periodic_C1 {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f)
    (hp : f (2 * π) = f 0) : Summable (mode f) := by
  let d := deriv f
  have hc : Continuous d := hf.continuous_deriv (by simp)
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc 0 (2 * π)) hc.continuousOn
  have h2 : MemLp d 2 (volume.restrict (Ioc 0 (2 * π))) :=
    MemLp.of_bound hc.aestronglyMeasurable B ((ae_restrict_mem measurableSet_Ioc).mono
      fun x hx ↦ hB x (Ioc_subset_Icc_self hx))
  have hd := (hasSum_sq_fourierCoeffOn Real.two_pi_pos h2).summable
  have hi : Summable (fun n : ℤ ↦ 1 / (n : ℝ)^2) :=
    Real.summable_one_div_int_pow.mpr (by norm_num)
  apply (hd.add hi).of_norm_bounded_eventually
  filter_upwards [Filter.eventually_cofinite_ne (0 : ℤ)] with n hn
  have hv := fourierCoeffOn_of_hasDerivAt Real.two_pi_pos hn
    (f := f) (f' := d) (fun x _ ↦ (hf.differentiable (by simp) x).hasDerivAt)
    (hc.intervalIntegrable _ _)
  have hmode : mode d n = I * n * mode f n := by
    change mode f n = _ at hv
    rw [hp, sub_self, mul_zero, zero_sub] at hv
    rw [hv]
    dsimp [mode]
    push_cast
    field_simp [Real.pi_ne_zero, hn, I_ne_zero]
    ring
  have hnorm := congrArg norm hmode
  simp only [norm_mul, norm_I, norm_intCast, one_mul] at hnorm
  have ha : (0 : ℝ) < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
  change ‖mode f n‖ ≤ ‖mode d n‖ ^ 2 + 1 / (n : ℝ)^2
  rw [← sq_abs (n : ℝ), hnorm]
  field_simp [ha.ne']
  nlinarith [sq_nonneg (‖mode f n‖ * |(n : ℝ)|^2 - 1)]

private theorem fourier_angle (n : ℤ) (θ : ℝ) :
    fourier n (θ : AddCircle (2*π)) = exp ((θ : ℂ) * I) ^ n := by
  rw [fourier_coe_apply, ← Complex.exp_int_mul]
  congr 1
  push_cast
  field_simp [Real.pi_ne_zero]

/-- The Fourier series of the restriction of a smooth function to a circle,
with the usual powers of its unit direction. -/
theorem hasSum_circle_fourier_modes (U : ℂ → ℝ) (hU : ContDiff ℝ 1 U)
    (r : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    HasSum (fun m : ℤ ↦
      fourierCoeffOn Real.two_pi_pos (fun θ ↦ (U (circleMap 0 r θ) : ℂ)) m * z^m)
      (U ((r : ℂ)*z) : ℂ) := by
  let : Fact (0 < 2 * π) := ⟨two_pi_pos⟩
  let f (θ : ℝ) : ℂ := U (circleMap 0 r θ)
  have hf : ContDiff ℝ 1 f := by
    apply ofRealCLM.contDiff.comp
    apply hU.comp
    unfold circleMap
    exact contDiff_const.add (contDiff_const.mul
      ((show ContDiff ℝ 1 Complex.exp from Complex.contDiff_exp).comp
        (ofRealCLM.contDiff.mul contDiff_const)))
  have hp : f (2*π) = f 0 := by
    simp [f, circleMap, Complex.exp_two_pi_mul_I]
  let F : C(AddCircle (2*π), ℂ) :=
    ⟨fun x ↦ (U ((r : ℂ) * fourier 1 x) : ℂ),
      continuous_ofReal.comp (hU.continuous.comp (continuous_const.mul (fourier 1).continuous))⟩
  have hF (t : ℝ) : F (t : AddCircle (2*π)) = f t := by
    change (U ((r : ℂ) * fourier 1 (t : AddCircle (2*π))) : ℂ) = _
    rw [fourier_angle]
    simp [f,circleMap]
  have he (n : ℤ) : fourierCoeff F n = mode f n := by
    rw [fourierCoeff_eq_intervalIntegral _ _ 0, mode, fourierCoeffOn_eq_integral]
    simp only [fourier_coe_apply, hF, sub_zero, zero_add]
  have hs : Summable (fourierCoeff F) :=
    (summable_modes_of_periodic_C1 hf hp).congr fun n ↦ (he n).symm
  have hx : exp ((z.arg : ℂ)*I) = z := by simpa [hz] using norm_mul_exp_arg_mul_I z
  simpa only [he, hF, fourier_angle, smul_eq_mul, hx, f, circleMap, zero_add] using
    has_pointwise_sum_fourier_series_of_summable hs (z.arg : AddCircle (2*π))

/-- The interval coefficient is exactly the paper's normalized complex integral. -/
theorem circle_fourier_mode_integral (U : ℂ → ℝ) (r : ℝ) (m : ℤ) :
    fourierCoeffOn Real.two_pi_pos (fun θ ↦ (U (circleMap 0 r θ) : ℂ)) m =
      (2 * (π : ℂ))⁻¹ * ∫ θ : ℝ in 0..2*π,
        (U ((r : ℂ) * exp (↑θ * I)) : ℂ) * exp (-(m : ℂ) * θ * I) := by
  rw [fourierCoeffOn_eq_integral]
  simp only [real_smul, smul_eq_mul, ofReal_inv, ofReal_mul, ofReal_ofNat,
    sub_zero, one_div, fourier_coe_apply, Int.cast_neg, circleMap, zero_add]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  rw [mul_comm]
  push_cast
  field_simp [Real.pi_ne_zero]

/-- For real inputs, reversing an angular frequency conjugates its coefficient. -/
theorem circle_fourier_mode_neg (U : ℂ → ℝ) (r : ℝ) (m : ℤ) :
    fourierCoeffOn Real.two_pi_pos (fun θ ↦ (U (circleMap 0 r θ) : ℂ)) (-m) =
      star (fourierCoeffOn Real.two_pi_pos (fun θ ↦ (U (circleMap 0 r θ) : ℂ)) m) := by
  simp only [circle_fourier_mode_integral, Int.cast_neg, neg_neg]
  change _ = (starRingEnd ℂ) _
  rw [map_mul, map_inv₀, map_mul, Complex.conj_ofReal, map_ofNat,
    intervalIntegral.integral_of_le two_pi_pos.le, intervalIntegral.integral_of_le two_pi_pos.le,
    ← integral_conj]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with θ
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, map_mul, map_neg,
    map_intCast, Complex.conj_ofReal, Complex.conj_I]
  congr 2
  ring

end CriticalPoint
