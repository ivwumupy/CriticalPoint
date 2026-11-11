module

public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-! Symmetry reduction of the angular Bessel integral in (A.5). -/

public section
open Complex MeasureTheory

namespace CriticalPoint

/-- The Fourier coefficient of the angular Bessel kernel reduces to a cosine
integral on the first quadrant. -/
theorem besselJ_quadrant_integral (p q : ℤ) (r : ℂ) :
    (∫ t in (0 : ℝ)..2 * Real.pi,
      besselJ (p + q : ℤ) (2 * r * Real.cos t) * exp (-((p-q : ℤ) : ℂ) * t * I)) =
    4 * ∫ t in (0 : ℝ)..Real.pi/2,
      besselJ (p + q : ℤ) (2 * r * Real.cos t) * (Real.cos ((p-q : ℤ) * t) : ℂ) := by
  let k := p-q
  let b (t : ℝ) := besselJ (p+q : ℤ) (2 * r * Real.cos t)
  let e (t : ℝ) := exp (-(k : ℂ) * t * I)
  let f := fun t ↦ b t * e t
  have hB : Continuous (besselJ (p+q : ℤ)) :=
    continuous_iff_continuousAt.mpr fun x ↦ (analyticAt_besselJ_int _ x).continuousAt
  have hc : Continuous f := by
    have hb : Continuous b := hB.comp (by fun_prop)
    exact hb.mul (by dsimp [e]; fun_prop)
  have hsign : (-1 : ℂ) ^ (p+q) * (-1 : ℂ) ^ (-k) = 1 := by
    rw [← zpow_add₀ (by norm_num)]
    have h : p+q + -k = 2*q := by dsimp [k]; ring
    rw [h, zpow_mul]
    norm_num
  have hphase : exp (-(k : ℂ) * Real.pi * I) = (-1 : ℂ) ^ (-k) := by
    rw [← exp_pi_mul_I, ← exp_int_mul]
    push_cast
    congr 1
    ring
  have hshift (t : ℝ) : f (t + Real.pi) = f t := by
    dsimp [f, b, e]
    rw [Real.cos_add_pi, ofReal_neg, mul_neg, besselJ_int_neg, ofReal_add,
      show -(k : ℂ) * (t + (Real.pi : ℂ)) * I =
        -(k : ℂ) * t * I + -(k : ℂ) * Real.pi * I by ring, exp_add, hphase]
    linear_combination b t * e t * hsign
  have hpair (t : ℝ) : f t + f (Real.pi - t) =
      2 * (b t * (Real.cos ((k : ℝ) * t) : ℂ)) := by
    rw [show Real.pi-t = -t + Real.pi by ring, hshift]
    dsimp only [f, b, e]
    rw [Real.cos_neg, ofReal_neg, ofReal_cos ((k : ℝ) * t), ofReal_mul, ofReal_intCast,
      Complex.cos]
    ring_nf
  have hπ := intervalIntegral.integral_comp_add_right (a := 0) (b := Real.pi) f Real.pi
  simp only [zero_add, ← two_mul, hshift] at hπ
  have hmid := intervalIntegral.integral_comp_sub_left (a := 0) (b := Real.pi / 2) f Real.pi
  rw [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hmid
  have hc' : Continuous (fun t ↦ f (Real.pi - t)) := hc.comp (continuous_const.sub continuous_id)
  have half : (∫ t in (0 : ℝ)..Real.pi, f t) =
      2 * ∫ t in (0 : ℝ)..Real.pi/2, b t * (Real.cos ((k : ℝ) * t) : ℂ) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (Real.pi/2))
      (hc.intervalIntegrable _ Real.pi), ← hmid, ← intervalIntegral.integral_add
      (hc.intervalIntegrable _ _) (hc'.intervalIntegrable _ _)]
    simp_rw [hpair, intervalIntegral.integral_const_mul]
  change (∫ t in (0 : ℝ)..2 * Real.pi, f t) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 Real.pi)
      (hc.intervalIntegrable _ (2 * Real.pi)), ← hπ, half]
  dsimp only [k, b]
  ring

end CriticalPoint
