module

public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.LinearAlgebra.Complex.Determinant
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The angular kernel of an arbitrary invertible real-linear map

For every real continuous linear equivalence `A : ℂ ≃L[ℝ] ℂ`, the genuine
angular integral of `‖A(exp(θ*I))‖⁻²` on `0..2π` is `2π / |det A|`.
There is no diagonal, symmetric, complex-linear, isometric or orientation
assumption. Continuity and injectivity prove integrability on the compact
angular interval.

The actual values of `A` at `1,I` give `A z = α*z + β*conj z`, and the real
basis determinant is `‖α‖²−‖β‖²`. Invertibility makes one coefficient strictly
dominant. According to its sign, choose `(c,d)=(β,α)` or `(conj α,conj β)`.
On the unit circle, `‖c+d*z²‖=‖A z‖` and `‖c‖²−‖d‖²=|det A|`. The rational
function `(c−d*z²)/(c+d*z²)` has no closed-unit-disk pole. Its boundary real
part is `|det A|/‖A z‖²`, so the genuine complex mean-value theorem gives the
answer, with the exact real `2π` normalization.

This is the arbitrary-map extension of the diagonal angular computation used
in Gu–Yau, Proposition 2.2. A later original-metric critical residue needs this
extension because its map `T₀ * H_chart` is not generally diagonal or isometric.
No metric perturbation estimate, geometric residue or full divergence identity
is asserted here.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

open Complex MeasureTheory Metric Real Set
open scoped ComplexConjugate

noncomputable section
namespace CriticalPoint

private def linearEllipseAlpha (A : ℂ ≃L[ℝ] ℂ) : ℂ := (A 1 - I * A I) / 2
private def linearEllipseBeta (A : ℂ ≃L[ℝ] ℂ) : ℂ := (A 1 + I * A I) / 2

private lemma linearEllipse_repr (A : ℂ ≃L[ℝ] ℂ) (z : ℂ) :
    A z = linearEllipseAlpha A * z + linearEllipseBeta A * conj z := by
  have hz : z = z.re • (1 : ℂ) + z.im • I := by
    apply Complex.ext <;> simp
  have hA : A z = z.re • A 1 + z.im • A I := by
    calc
      A z = A (z.re • (1 : ℂ) + z.im • I) := congrArg A hz
      _ = _ := by rw [map_add, map_smul, map_smul]
  rw [hA]
  apply Complex.ext <;> simp [linearEllipseAlpha, linearEllipseBeta] <;> ring

private lemma linearEllipse_det (A : ℂ ≃L[ℝ] ℂ) :
    LinearMap.det A.toLinearMap = ‖linearEllipseAlpha A‖ ^ 2 - ‖linearEllipseBeta A‖ ^ 2 := by
  have hd : LinearMap.det A.toLinearMap =
      (A 1).re * (A I).im - (A I).re * (A 1).im := by
    rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply]
  rw [hd, ← Complex.normSq_eq_norm_sq (linearEllipseAlpha A),
    ← Complex.normSq_eq_norm_sq (linearEllipseBeta A)]
  simp [linearEllipseAlpha, linearEllipseBeta, Complex.normSq_apply]
  ring

private lemma linearEllipse_unit_norms (A : ℂ ≃L[ℝ] ℂ) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖linearEllipseBeta A + linearEllipseAlpha A * z ^ 2‖ = ‖A z‖ ∧
      ‖conj (linearEllipseAlpha A) + conj (linearEllipseBeta A) * z ^ 2‖ = ‖A z‖ := by
  have hzz : conj z * z = (1 : ℂ) := by
    rw [← Complex.normSq_eq_conj_mul_self]
    simp only [Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]
  have hneg : linearEllipseBeta A + linearEllipseAlpha A * z ^ 2 = A z * z := by
    rw [linearEllipse_repr]
    calc
      _ = linearEllipseAlpha A * (z * z) + linearEllipseBeta A * (conj z * z) := by
        rw [hzz]
        ring
      _ = _ := by ring
  have hpos : conj (linearEllipseAlpha A) + conj (linearEllipseBeta A) * z ^ 2 =
      conj (A z) * z := by
    rw [linearEllipse_repr]
    simp only [map_add, map_mul, Complex.conj_conj]
    calc
      _ = conj (linearEllipseAlpha A) * (conj z * z) +
          conj (linearEllipseBeta A) * (z * z) := by
        rw [hzz]
        ring
      _ = _ := by ring
  exact ⟨by rw [hneg, norm_mul, hz, mul_one],
    by rw [hpos, norm_mul, Complex.norm_conj, hz, mul_one]⟩

private lemma linearEllipse_data (A : ℂ ≃L[ℝ] ℂ) :
    ∃ c d : ℂ, ‖d‖ < ‖c‖ ∧
      (∀ z : ℂ, ‖z‖ = 1 → ‖c + d * z ^ 2‖ = ‖A z‖) ∧
      |LinearMap.det A.toLinearMap| = ‖c‖ ^ 2 - ‖d‖ ^ 2 := by
  have hd : LinearMap.det A.toLinearMap ≠ 0 := A.toLinearEquiv.isUnit_det'.ne_zero
  have hn : ‖linearEllipseAlpha A‖ ≠ ‖linearEllipseBeta A‖ := by
    intro h
    apply hd
    rw [linearEllipse_det, h, sub_self]
  rcases lt_or_gt_of_ne hn with hab | hba
  · refine ⟨linearEllipseBeta A, linearEllipseAlpha A, hab,
      fun z hz ↦ (linearEllipse_unit_norms A z hz).1, ?_⟩
    have hneg : ‖linearEllipseAlpha A‖ ^ 2 - ‖linearEllipseBeta A‖ ^ 2 < 0 := by
      nlinarith [norm_nonneg (linearEllipseAlpha A), norm_nonneg (linearEllipseBeta A)]
    rw [linearEllipse_det, abs_of_neg hneg]
    ring
  · refine ⟨conj (linearEllipseAlpha A), conj (linearEllipseBeta A),
      by simpa only [Complex.norm_conj] using hba,
      fun z hz ↦ (linearEllipse_unit_norms A z hz).2, ?_⟩
    have hpos : 0 < ‖linearEllipseAlpha A‖ ^ 2 - ‖linearEllipseBeta A‖ ^ 2 := by
      nlinarith [norm_nonneg (linearEllipseAlpha A), norm_nonneg (linearEllipseBeta A)]
    rw [linearEllipse_det, Complex.norm_conj, Complex.norm_conj, abs_of_pos hpos]

private lemma linearEllipse_denominator_ne_zero (c d : ℂ) (hcd : ‖d‖ < ‖c‖)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : c + d * z ^ 2 ≠ 0 := by
  have hnorm : ‖d * z ^ 2‖ < ‖c‖ := by
    rw [norm_mul, norm_pow]
    calc
      ‖d‖ * ‖z‖ ^ 2 ≤ ‖d‖ * 1 := by
        gcongr
        nlinarith [norm_nonneg z]
      _ < ‖c‖ := by simpa only [mul_one] using hcd
  intro hzero
  have heq : d * z ^ 2 = -c := by linear_combination hzero
  rw [heq, norm_neg] at hnorm
  exact (lt_irrefl _) hnorm

private lemma linearEllipse_rational_re (c w : ℂ) :
    ((c - w) / (c + w)).re = (‖c‖ ^ 2 - ‖w‖ ^ 2) / ‖c + w‖ ^ 2 := by
  rw [Complex.div_re, Complex.normSq_eq_norm_sq, ← add_div,
    Complex.sub_re, Complex.add_re, Complex.sub_im, Complex.add_im]
  calc
    _ = ((c.re * c.re + c.im * c.im) - (w.re * w.re + w.im * w.im)) /
        ‖c + w‖ ^ 2 := by congr 1; ring
    _ = _ := by simp [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]

private lemma linearEllipse_integral_poly (c d : ℂ) (hcd : ‖d‖ < ‖c‖) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), (‖c + d * (circleMap 0 1 θ) ^ 2‖ ^ 2)⁻¹) =
      2 * Real.pi / (‖c‖ ^ 2 - ‖d‖ ^ 2) := by
  have hc : c ≠ 0 := by
    intro hzero
    rw [hzero, norm_zero] at hcd
    exact (not_lt_of_ge (norm_nonneg d)) hcd
  have hd : 0 < ‖c‖ ^ 2 - ‖d‖ ^ 2 := by
    nlinarith [norm_nonneg c, norm_nonneg d]
  let F : ℂ → ℂ := fun z ↦ (c - d * z ^ 2) / (c + d * z ^ 2)
  have hF : DiffContOnCl ℂ F (ball 0 |(1 : ℝ)|) := by
    apply DifferentiableOn.diffContOnCl
    rw [abs_one, closure_ball _ one_ne_zero]
    apply DifferentiableOn.div (by fun_prop) (by fun_prop)
    intro z hz
    exact linearEllipse_denominator_ne_zero c d hcd (by simpa using hz)
  have hFc : CircleIntegrable F 0 1 :=
    (hF.continuousOn_ball.mono sphere_subset_closedBall).circleIntegrable'
  have havg : Real.circleAverage (Complex.reCLM ∘ F) 0 1 = 1 := by
    rw [Complex.reCLM.circleAverage_comp_comm hFc, hF.circleAverage]
    change (F 0).re = 1
    simp only [F, zero_pow two_ne_zero, mul_zero, sub_zero, add_zero, div_self hc,
      Complex.one_re]
  have hpoint (θ : ℝ) : (Complex.reCLM ∘ F) (circleMap 0 1 θ) =
      (‖c‖ ^ 2 - ‖d‖ ^ 2) * (‖c + d * (circleMap 0 1 θ) ^ 2‖ ^ 2)⁻¹ := by
    change (F (circleMap 0 1 θ)).re = _
    dsimp only [F]
    rw [linearEllipse_rational_re]
    simp only [norm_mul, norm_pow, norm_circleMap_zero, abs_one, one_pow, mul_one,
      div_eq_mul_inv]
  rw [Real.circleAverage_def] at havg
  simp_rw [hpoint] at havg
  rw [intervalIntegral.integral_const_mul, smul_eq_mul] at havg
  apply (eq_div_iff hd.ne').mpr
  have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have h := congrArg (fun x : ℝ ↦ (2 * Real.pi) * x) havg
  rw [← mul_assoc, mul_inv_cancel₀ hpi, one_mul, mul_one] at h
  simpa only [mul_comm] using h

private lemma linearEllipse_integrable_value (A : ℂ ≃L[ℝ] ℂ) :
    IntervalIntegrable (fun θ : ℝ ↦ (‖A (Complex.exp (θ * I))‖ ^ 2)⁻¹)
      volume 0 (2 * Real.pi) ∧
    (∫ θ in (0 : ℝ)..(2 * Real.pi), (‖A (Complex.exp (θ * I))‖ ^ 2)⁻¹) =
      2 * Real.pi / |LinearMap.det A.toLinearMap| := by
  constructor
  · have hc : Continuous (fun θ : ℝ ↦ ‖A (Complex.exp (θ * I))‖ ^ 2) := by
      fun_prop
    have hn (θ : ℝ) : A (Complex.exp (θ * I)) ≠ 0 := by
      intro h
      apply Complex.exp_ne_zero (θ * I)
      apply A.injective
      simpa only [map_zero] using h
    exact (hc.inv₀ (fun θ ↦ pow_ne_zero _ (norm_ne_zero_iff.mpr (hn θ)))).intervalIntegrable _ _
  · obtain ⟨c, d, hcd, hnorm, hdet⟩ := linearEllipse_data A
    rw [hdet]
    calc
      _ = ∫ θ in (0 : ℝ)..(2 * Real.pi), (‖c + d * (circleMap 0 1 θ) ^ 2‖ ^ 2)⁻¹ := by
        apply intervalIntegral.integral_congr
        intro θ _
        dsimp only
        rw [hnorm (circleMap 0 1 θ) (by simp)]
        simp only [circleMap_zero, Complex.ofReal_one, one_mul]
      _ = _ := linearEllipse_integral_poly c d hcd

/-- The reciprocal squared-radius integral for any invertible real-linear map,
with the absolute real determinant and no orientation restriction. -/
theorem integral_inv_norm_sq_linearEquiv (A : ℂ ≃L[ℝ] ℂ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), (‖A (Complex.exp (θ * I))‖ ^ 2)⁻¹) =
      2 * Real.pi / |LinearMap.det A.toLinearMap| :=
  (linearEllipse_integrable_value A).2

end CriticalPoint
