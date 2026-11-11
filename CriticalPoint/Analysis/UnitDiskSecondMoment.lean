module

public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# The isotropic second moment of the unit disk

For Lebesgue area on `ℂ`, the integral of `L z * inner ℝ v z` over the open
unit disk is `(Real.pi / 4) * L v`, for every real continuous linear functional
`L` and every vector `v`. There are no moment or integrability hypotheses.

The proof restricts Mathlib's complex polar change of variables to radii in
`(0, 1)`. The radial integral is `∫ r^3 = 1/4`; the angular square integrals
of sine and cosine are `pi`, and their mixed integral is zero. These give the
three scalar coordinate moments. Decomposing `L` in the real basis `1, I`
then proves the bilinear identity. Continuity on the compact closed disk
supplies the integrability needed for additivity.

This is the exact constant in the Taylor-kernel step of Gu–Yau, Theorem 5.4
(`critical-points.pdf`, p. 19; extraction lines 1024–1029). It feeds the
ball-moment proof of distributional harmonicity; no surface regularity or
vanishing-divergence statement is assumed or concluded in this module.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

open MeasureTheory Set Real

namespace CriticalPoint

private theorem integral_unitDisk_eq_polar (f : ℂ → ℝ) :
    (∫ z in Metric.ball (0 : ℂ) 1, f z) =
      ∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (-π) π,
        p.1 * f (Complex.polarCoord.symm p) := by
  rw [← integral_indicator Metric.isOpen_ball.measurableSet,
    ← Complex.integral_comp_polarCoord_symm]
  let S : Set (ℝ × ℝ) := {p | p.1 < 1}
  have hS : MeasurableSet S := measurableSet_lt continuous_fst.measurable measurable_const
  calc
    _ = ∫ p in polarCoord.target,
        S.indicator (fun p ↦ p.1 * f (Complex.polarCoord.symm p)) p := by
      apply setIntegral_congr_fun polarCoord.open_target.measurableSet
      intro p hp
      have hp0 : 0 < p.1 := hp.1
      simp only [smul_eq_mul, Set.indicator_apply]
      by_cases hp1 : p.1 < 1 <;> simp [S, hp1, abs_of_pos hp0]
    _ = ∫ p in polarCoord.target ∩ S, p.1 * f (Complex.polarCoord.symm p) :=
      setIntegral_indicator hS
    _ = _ := by
      have hset : polarCoord.target ∩ S = Ioo (0 : ℝ) 1 ×ˢ Ioo (-π) π := by
        ext p
        simp only [polarCoord_target, S, mem_inter_iff, mem_prod, mem_Ioi,
          mem_ofPred_eq, mem_Ioo]
        tauto
      rw [hset]

private theorem integral_radial_cube : (∫ r in Ioo (0 : ℝ) 1, r ^ 3) = 1 / 4 := by
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_pow]
  norm_num

private theorem integral_angle_cos_sq : (∫ t in Ioo (-π) π, cos t ^ 2) = π := by
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π), integral_cos_sq]
  simp

private theorem integral_angle_sin_sq : (∫ t in Ioo (-π) π, sin t ^ 2) = π := by
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π), integral_sin_sq]
  simp

private theorem integral_angle_mixed : (∫ t in Ioo (-π) π, sin t * cos t) = 0 := by
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π), integral_sin_mul_cos₁]
  simp

private theorem integral_unitDisk_re_sq :
    (∫ z in Metric.ball (0 : ℂ) 1, z.re ^ 2) = π / 4 := by
  rw [integral_unitDisk_eq_polar]
  calc
    _ = ∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (-π) π, p.1 ^ 3 * cos p.2 ^ 2 := by
      apply setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
      intro p _
      simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
      ring
    _ = (∫ r in Ioo (0 : ℝ) 1, r ^ 3) * (∫ t in Ioo (-π) π, cos t ^ 2) := by
      rw [← setIntegral_prod_mul, Measure.volume_eq_prod]
    _ = π / 4 := by rw [integral_radial_cube, integral_angle_cos_sq]; ring

private theorem integral_unitDisk_im_sq :
    (∫ z in Metric.ball (0 : ℂ) 1, z.im ^ 2) = π / 4 := by
  rw [integral_unitDisk_eq_polar]
  calc
    _ = ∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (-π) π, p.1 ^ 3 * sin p.2 ^ 2 := by
      apply setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
      intro p _
      simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
      ring
    _ = (∫ r in Ioo (0 : ℝ) 1, r ^ 3) * (∫ t in Ioo (-π) π, sin t ^ 2) := by
      rw [← setIntegral_prod_mul, Measure.volume_eq_prod]
    _ = π / 4 := by rw [integral_radial_cube, integral_angle_sin_sq]; ring

private theorem integral_unitDisk_re_mul_im :
    (∫ z in Metric.ball (0 : ℂ) 1, z.re * z.im) = 0 := by
  rw [integral_unitDisk_eq_polar]
  calc
    _ = ∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (-π) π, p.1 ^ 3 * (sin p.2 * cos p.2) := by
      apply setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
      intro p _
      simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
      ring
    _ = (∫ r in Ioo (0 : ℝ) 1, r ^ 3) * (∫ t in Ioo (-π) π, sin t * cos t) := by
      rw [← setIntegral_prod_mul, Measure.volume_eq_prod]
    _ = 0 := by rw [integral_angle_mixed, mul_zero]

private theorem integrableOn_unitDisk_of_continuous {f : ℂ → ℝ} (hf : Continuous f) :
    IntegrableOn f (Metric.ball (0 : ℂ) 1) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) 1)).mono_set
    Metric.ball_subset_closedBall

private theorem linear_apply_re_im (L : ℂ →L[ℝ] ℝ) (z : ℂ) :
    L z = z.re * L 1 + z.im * L Complex.I := by
  have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    apply Complex.ext <;> simp
  calc
    L z = L (z.re • (1 : ℂ) + z.im • Complex.I) := congrArg L hz
    _ = _ := by rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- The exact isotropic second moment of the complex unit disk for Lebesgue area. -/
theorem integral_unitDisk_linear_mul_inner (L : ℂ →L[ℝ] ℝ) (v : ℂ) :
    (∫ z in Metric.ball (0 : ℂ) 1, L z * inner ℝ v z) = (π / 4) * L v := by
  have hrr : IntegrableOn (fun z : ℂ ↦ z.re ^ 2) (Metric.ball (0 : ℂ) 1) :=
    integrableOn_unitDisk_of_continuous (by fun_prop)
  have hii : IntegrableOn (fun z : ℂ ↦ z.im ^ 2) (Metric.ball (0 : ℂ) 1) :=
    integrableOn_unitDisk_of_continuous (by fun_prop)
  have hri : IntegrableOn (fun z : ℂ ↦ z.re * z.im) (Metric.ball (0 : ℂ) 1) :=
    integrableOn_unitDisk_of_continuous (by fun_prop)
  have hsplit (z : ℂ) : L z * inner ℝ v z =
      (L 1 * v.re) * z.re ^ 2 + (L Complex.I * v.im) * z.im ^ 2 +
        (L 1 * v.im + L Complex.I * v.re) * (z.re * z.im) := by
    rw [linear_apply_re_im]
    simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  simp_rw [hsplit]
  rw [integral_add ((hrr.const_mul _).fun_add (hii.const_mul _)) (hri.const_mul _),
    integral_add (hrr.const_mul _) (hii.const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul, integral_unitDisk_re_sq,
    integral_unitDisk_im_sq, integral_unitDisk_re_mul_im, linear_apply_re_im L v]
  ring

end CriticalPoint
