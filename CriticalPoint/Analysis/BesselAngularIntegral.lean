module

public import CriticalPoint.Analysis.BesselGeneratingSeries
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! The angular integral representation (A.8) in Gu–Yau. -/

public section
open MeasureTheory Filter Complex Real

namespace CriticalPoint

private theorem besselFourier_mode (n : ℤ) :
    (∫ t : ℝ in -π..π, Complex.exp ((n : ℂ) * I * t)) =
      if n = 0 then (2 * π : ℂ) else 0 := by
  split_ifs with hn
  · subst n
    simp [real_smul, two_mul]
  · rw [integral_exp_mul_complex (mul_ne_zero (Int.cast_ne_zero.mpr hn) I_ne_zero)]
    have h : Complex.exp ((n : ℂ) * I * π) = Complex.exp ((n : ℂ) * I * ↑(-π)) := by
      rw [show (n : ℂ) * I * π = (n : ℂ) * (2 * π * I) + (n : ℂ) * I * ↑(-π) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
    rw [h, sub_self, zero_div]

/-- Taking the angular Fourier coefficient of the Laurent generating function. -/
theorem besselJ_eq_integral_exp (m : ℤ) (r : ℝ) :
    besselJ m r = (∫ t : ℝ in -π..π, Complex.exp (↑(r * Real.sin t - m * t) * I)) /
      (2 * π) := by
  let F (n : ℤ) (t : ℝ) := besselJ n r * Complex.exp (((n - m : ℤ) : ℂ) * I * t)
  have hs : Summable (fun n : ℤ ↦ ‖besselJ n r‖) := by
    simpa using (hasSum_besselJ_generating r 1 one_ne_zero).summable.norm
  have hsum (t : ℝ) : HasSum (fun n ↦ F n t)
      (Complex.exp (↑(r * Real.sin t - m * t) * I)) := by
    let z := Complex.exp (t * I)
    have hv : (r : ℂ)/2*(z-z⁻¹) = ↑(r * Real.sin t) * I := by
      dsimp [z]
      rw [← Complex.exp_neg, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I]
      push_cast
      simp only [Complex.cos_neg, Complex.sin_neg]
      ring
    have h := (hasSum_besselJ_generating r z (Complex.exp_ne_zero _)).mul_right
      (Complex.exp (-(m : ℂ) * t * I))
    rw [hv, ← Complex.exp_add] at h
    convert h using 1
    · funext n
      dsimp only [F,z]
      rw [← Complex.exp_int_mul, mul_assoc (besselJ n r), ← Complex.exp_add]
      push_cast
      congr 2
      ring
    · push_cast
      congr 1
      ring
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence
    (a := -π) (b := π) (μ := volume) (F := F) (fun n _ ↦ ‖besselJ n r‖)
    (fun n ↦ (show Continuous (F n) by dsimp [F]; fun_prop).aestronglyMeasurable)
    (fun n ↦ ae_of_all _ fun t _ ↦ by simp [F, Complex.norm_exp])
    (ae_of_all _ fun _ _ ↦ hs) intervalIntegrable_const (ae_of_all _ fun t _ ↦ hsum t)
  have he (n : ℤ) : (∫ t : ℝ in -π..π, F n t) =
      if n = m then besselJ m r * (2 * π) else 0 := by
    dsimp only [F]
    rw [intervalIntegral.integral_const_mul, besselFourier_mode]
    by_cases hn : n = m <;> simp [hn, sub_eq_zero]
  simp_rw [he] at h
  rw [eq_div_iff (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))]
  exact (by simpa using h.tsum_eq)

private theorem fold_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (hf : Continuous f) (a : ℝ) :
    (∫ t in -a..a, f t) = ∫ t in 0..a, f t + f (-t) := by
  have hneg : Continuous (fun t : ℝ ↦ f (-t)) := hf.comp continuous_neg
  rw [intervalIntegral.integral_add (hf.intervalIntegrable 0 a)
    (hneg.intervalIntegrable 0 a), intervalIntegral.integral_comp_neg, neg_zero,
    add_comm, intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable ..)
      (hf.intervalIntegrable ..)]

/-- The real cosine integral on the half circle in (A.8). -/
theorem besselJ_eq_integral_cos (m : ℤ) (r : ℝ) :
    besselJ m r = ((∫ t : ℝ in 0..π, Real.cos (r * Real.sin t - m * t)) / π : ℝ) := by
  let θ (t : ℝ) := r * Real.sin t - m * t
  let f (t : ℝ) := Complex.exp (↑(θ t) * I)
  have hf : Continuous f := by dsimp [f, θ]; fun_prop
  have he (t : ℝ) : f t + f (-t) = 2 * (Real.cos (θ t) : ℂ) := by
    have hneg : θ (-t) = -θ t := by simp [θ]; ring
    dsimp only [f]
    rw [hneg, ofReal_neg, Complex.exp_mul_I, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos]
    ring
  rw [besselJ_eq_integral_exp]
  change (∫ t in -π..π, f t) / (2 * π) = _
  rw [fold_integral f hf]
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  push_cast
  ring

/-- The integral on the quarter circle used for stationary phase in Lemma A.1. -/
theorem besselJ_eq_quarter_integral_cos (m : ℤ) (r : ℝ) :
    besselJ m r = ((2 / π) * ∫ t : ℝ in 0..π/2,
      Real.cos (r * Real.cos t - m * π/2) * Real.cos (m * t) : ℝ) := by
  let f (t : ℝ) := Real.cos (r * Real.sin t - m * t)
  let g (t : ℝ) := f (π/2 + t)
  have hc : Continuous g := by dsimp [g,f]; fun_prop
  have hs : (∫ t in -(π/2)..π/2, g t) = ∫ t in 0..π, f t := by
    dsimp only [g]
    rw [intervalIntegral.integral_comp_add_left]
    congr 1 <;> ring
  have he (t : ℝ) : g t + g (-t) =
      2 * (Real.cos (r * Real.cos t - m * π/2) * Real.cos (m * t)) := by
    dsimp [g,f]
    simp only [Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two,
      one_mul, zero_mul, add_zero, Real.cos_neg]
    rw [show r * Real.cos t - m * (π/2 + t) = (r * Real.cos t - m * π/2) - m*t by ring,
      show r * Real.cos t - m * (π/2 + -t) = (r * Real.cos t - m * π/2) + m*t by ring,
      Real.cos_sub, Real.cos_add]
    ring
  rw [besselJ_eq_integral_cos]
  apply congrArg Complex.ofReal
  change (∫ t in 0..π, f t) / π = _
  rw [← hs, fold_integral g hc]
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul]
  ring

end CriticalPoint
