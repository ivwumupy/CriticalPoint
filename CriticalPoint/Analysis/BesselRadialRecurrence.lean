module

public import CriticalPoint.Analysis.BesselAngularIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Tactic

/-! Adjacent-order recurrences for the real Bessel functions in (A.2). -/

public section
open Real Complex Set Filter MeasureTheory
open scoped Topology

namespace CriticalPoint

private noncomputable def modeAngle (m : ℤ) (r t : ℝ) : ℝ := r * Real.sin t - m * t
private noncomputable def modeCos (m : ℤ) (r t : ℝ) : ℝ := Real.cos (modeAngle m r t)

private theorem mode_integral (m : ℤ) (r : ℝ) :
    (∫ t in 0..π, modeCos m r t) = (besselJ m r).re * π := by
  rw [besselJ_eq_integral_cos, ofReal_re, div_mul_cancel₀ _ Real.pi_ne_zero]
  rfl

private theorem mode_add (m : ℤ) (r t : ℝ) :
    modeCos (m-1) r t + modeCos (m+1) r t = 2 * modeCos m r t * Real.cos t := by
  have hm : modeAngle (m-1) r t = modeAngle m r t + t := by simp [modeAngle]; ring
  have hp : modeAngle (m+1) r t = modeAngle m r t - t := by simp [modeAngle]; ring
  simp only [modeCos, hm, hp, Real.cos_add, Real.cos_sub]
  ring

/-- Angular differentiation followed by integration over the half circle. -/
theorem besselJ_re_adjacent_sum (m : ℤ) (r : ℝ) :
    r * ((besselJ (m-1 : ℤ) r).re + (besselJ (m+1 : ℤ) r).re) =
      2 * m * (besselJ m r).re := by
  let F := fun t ↦ Real.sin (modeAngle m r t)
  let D := fun t ↦ modeCos m r t * (r * Real.cos t - m)
  have hD (t : ℝ) : HasDerivAt F (D t) t := by
    simpa [modeCos, modeAngle, F, D] using
      (((Real.hasDerivAt_sin t).const_mul r).sub ((hasDerivAt_id t).const_mul (m:ℝ))).sin
  have hc (k : ℤ) : IntervalIntegrable (modeCos k r) volume 0 π :=
    (show Continuous (modeCos k r) by unfold modeCos modeAngle; fun_prop).intervalIntegrable ..
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hD t)
    ((show Continuous D by dsimp [D,modeCos,modeAngle]; fun_prop).intervalIntegrable 0 π)
  have hF : F π - F 0 = 0 := by simp [F,modeAngle,Real.sin_int_mul_pi]
  rw [hF] at h
  have heq : (fun t ↦ (2:ℝ) * D t) = fun t ↦
      r * (modeCos (m-1) r t + modeCos (m+1) r t) - 2 * m * modeCos m r t := by
    funext t
    rw [mode_add]; dsimp [D]; ring
  have hzero : (∫ t in 0..π, (2:ℝ)*D t) = 0 := by rw [intervalIntegral.integral_const_mul,h,mul_zero]
  rw [heq, intervalIntegral.integral_sub (((hc _).add (hc _)).const_mul _) ((hc _).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hc _) (hc _), mode_integral, mode_integral, mode_integral] at hzero
  apply (mul_right_inj' Real.pi_ne_zero).mp
  linarith only [hzero]

/-- Differentiating the Bessel function in its real argument produces half the
difference of the two adjacent orders. -/
theorem hasDerivAt_besselJ_re_adjacent (m : ℤ) (r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (besselJ m x).re)
      (((besselJ (m-1 : ℤ) r).re - (besselJ (m+1 : ℤ) r).re)/2) r := by
  let D (x t : ℝ) := -Real.sin (modeAngle m x t) * Real.sin t
  have hD (x t : ℝ) : HasDerivAt (fun s ↦ modeCos m s t) (D x t) x := by
    simpa [modeCos,modeAngle,D] using
      (((hasDerivAt_id x).mul_const (Real.sin t)).sub_const ((m:ℝ)*t)).cos
  have hc (k : ℤ) (s : ℝ) : Continuous (modeCos k s) := by unfold modeCos modeAngle; fun_prop
  have h := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := modeCos m) (F' := D) (s := univ) (x₀ := r) (a := 0) (b := π) (μ := volume)
    (bound := fun _ ↦ (1 : ℝ)) univ_mem
    (Eventually.of_forall fun s ↦ (hc m s).aestronglyMeasurable)
    ((hc m r).intervalIntegrable ..)
    (show Continuous (D r) by dsimp [D,modeAngle]; fun_prop).aestronglyMeasurable
    (Eventually.of_forall fun t _ s _ ↦ by
      dsimp [D]; rw [abs_mul, abs_neg]
      simpa only [one_mul] using mul_le_mul (Real.abs_sin_le_one _)
        (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one)
    intervalIntegrable_const (Eventually.of_forall fun t _ s _ ↦ hD s t)).2.div_const π
  have hfun : (fun x : ℝ ↦ (besselJ m x).re) = fun x ↦ (∫ t in 0..π, modeCos m x t) / π := by
    funext x; rw [mode_integral,mul_div_cancel_right₀ _ Real.pi_ne_zero]
  rw [hfun]
  convert h using 1
  have heq : (fun t ↦ modeCos (m-1) r t - modeCos (m+1) r t) = fun t ↦ 2 * D r t := by
    funext t
    have hm : modeAngle (m-1) r t = modeAngle m r t + t := by simp [modeAngle]; ring
    have hp : modeAngle (m+1) r t = modeAngle m r t - t := by simp [modeAngle]; ring
    simp only [modeCos,hm,hp,Real.cos_add,Real.cos_sub,D]; ring
  have he := congrArg (fun f : ℝ → ℝ ↦ ∫ t in 0..π, f t) heq
  change (∫ t in 0..π, modeCos (m-1) r t - modeCos (m+1) r t) = ∫ t in 0..π, 2 * D r t at he
  rw [intervalIntegral.integral_sub ((hc _ _).intervalIntegrable ..) ((hc _ _).intervalIntegrable ..),
    mode_integral, mode_integral, intervalIntegral.integral_const_mul] at he
  field_simp
  linarith only [he]

end CriticalPoint
