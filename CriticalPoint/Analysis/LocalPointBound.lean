module

public import CriticalPoint.Geometry.Surface
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Native planar pointwise control from L2 and a gradient bound

On a positive-radius open ball in the original Euclidean `Plane`, a C1 real
function with native L2 control and pointwise gradient bound `L ≥ 0` satisfies
`‖u x‖ ≤ C * (‖u‖₂ + L)` at every point of that ball. The positive constant
is chosen using only the ball, before the function and gradient bound. Neither
boundary regularity nor compact support is required.

The Riesz isometry identifies the gradient norm with the norm of the actual
Frechet derivative. The mean-value inequality on the convex ball bounds
`‖u x‖` by `‖u y‖ + 2 * R * L`. Integrating with respect to its native Lebesgue
volume, then applying the L2-to-L1 Holder inequality, gives the coefficient
`1 / sqrt(volume.real (ball a R))` for the L2 norm. A positive constant larger
than this coefficient and `2 * R` proves the stated bound.

Source role: the elementary value estimate used after local gradient control
in the chartwise proof of the C1 tensor estimate in Gu–Yau,
`critical-points.pdf`, Theorem 3.6, p. 11. The paper states that estimate through
elliptic regularity and Sobolev embedding. This module supplies only the planar
value step; the tensor equation and its gradient bound are separate results.
-/

public section

open MeasureTheory Set Metric
open scoped ENNReal ContDiff

noncomputable section
namespace CriticalPoint

/-- A ball-dependent constant controls every value by the native L2 norm and
a uniform bound on the actual Euclidean gradient. -/
theorem norm_le_L2_add_gradient_bound (a : Plane) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : Plane → ℝ) (L : ℝ),
      ContDiffOn ℝ 1 u (ball a R) →
      MemLp u 2 (volume.restrict (ball a R)) →
      0 ≤ L →
      (∀ y ∈ ball a R,
        ‖(InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ u y)‖ ≤ L) →
      ∀ x ∈ ball a R,
        ‖u x‖ ≤ C * ((eLpNorm u 2 (volume.restrict (ball a R))).toReal + L) := by
  let V : ℝ≥0∞ := volume (ball a R)
  have hVfinite : V ≠ ⊤ := measure_ball_ne_top
  let : IsFiniteMeasure (volume.restrict (ball a R)) :=
    isFiniteMeasure_restrict.mpr hVfinite
  have hVpos : 0 < V := Metric.measure_ball_pos volume a hR
  have hVreal : 0 < V.toReal := ENNReal.toReal_pos hVpos.ne' hVfinite
  let D : ℝ≥0∞ := V ^ (1 / 2 : ℝ)
  have hDfinite : D ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hVfinite
  let C : ℝ := D.toReal / V.toReal + 2 * R + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro u L hu hu₂ hL hgrad x hx
  have hderiv (y : Plane) (hy : y ∈ ball a R) : ‖fderiv ℝ u y‖ ≤ L := by
    simpa only [(InnerProductSpace.toDual ℝ Plane).symm.norm_map] using hgrad y hy
  have hdiff (y : Plane) (hy : y ∈ ball a R) : DifferentiableAt ℝ u y :=
    (hu.differentiableOn_one y hy).differentiableAt (isOpen_ball.mem_nhds hy)
  have hpoint (y : Plane) (hy : y ∈ ball a R) : ‖u x‖ ≤ ‖u y‖ + 2 * R * L := by
    have hm := (convex_ball a R).norm_image_sub_le_of_norm_fderiv_le hdiff hderiv hy hx
    have hxy : ‖x - y‖ ≤ 2 * R := by
      rw [← dist_eq_norm]
      have hxR : dist x a < R := mem_ball.mp hx
      have hyR : dist a y < R := by simpa only [dist_comm] using mem_ball.mp hy
      linarith [dist_triangle x a y]
    have hb := hm.trans (mul_le_mul_of_nonneg_left hxy hL)
    linarith [norm_sub_norm_le (u x) (u y)]
  have hu₁ : Integrable u (volume.restrict (ball a R)) := hu₂.integrable (by norm_num)
  have hcmp : eLpNorm u 1 (volume.restrict (ball a R)) ≤
      eLpNorm u 2 (volume.restrict (ball a R)) * D := by
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (μ := volume.restrict (ball a R)) (p := 1) (q := 2) (by norm_num)
      hu₂.aestronglyMeasurable
    norm_num [Measure.restrict_apply_univ, D, V] at h ⊢
    exact h
  have hL1 : (∫ y in ball a R, ‖u y‖ ∂volume) ≤
      (eLpNorm u 2 (volume.restrict (ball a R))).toReal * D.toReal := by
    have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top hu₂.eLpNorm_ne_top hDfinite) hcmp
    rw [ENNReal.toReal_mul, eLpNorm_one_eq_lintegral_enorm hu₂.aestronglyMeasurable,
      ← integral_norm_eq_lintegral_enorm hu₂.aestronglyMeasurable] at ht
    exact ht
  have hcInt : IntegrableOn (fun _ : Plane ↦ ‖u x‖) (ball a R) volume :=
    integrableOn_const hVfinite
  have heInt : IntegrableOn (fun _ : Plane ↦ 2 * R * L) (ball a R) volume :=
    integrableOn_const hVfinite
  have hint := setIntegral_mono_on hcInt (hu₁.norm.add heInt) measurableSet_ball hpoint
  simp only [Pi.add_apply] at hint
  rw [setIntegral_const, integral_add hu₁.norm heInt, setIntegral_const] at hint
  simp only [smul_eq_mul] at hint
  have hvalue : ‖u x‖ ≤
      D.toReal / V.toReal * (eLpNorm u 2 (volume.restrict (ball a R))).toReal + 2 * R * L := by
    apply (sub_le_iff_le_add).mp
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hVreal).mpr
    change V.toReal * ‖u x‖ ≤ _ + V.toReal * (2 * R * L) at hint
    nlinarith [hint, hL1]
  have hCD : D.toReal / V.toReal ≤ C := by dsimp [C]; linarith
  have hCR : 2 * R ≤ C := by
    have : 0 ≤ D.toReal / V.toReal := div_nonneg ENNReal.toReal_nonneg hVreal.le
    dsimp [C]
    linarith
  calc
    ‖u x‖ ≤ D.toReal / V.toReal *
        (eLpNorm u 2 (volume.restrict (ball a R))).toReal + 2 * R * L := hvalue
    _ ≤ C * (eLpNorm u 2 (volume.restrict (ball a R))).toReal + C * L :=
      add_le_add (mul_le_mul_of_nonneg_right hCD ENNReal.toReal_nonneg)
        (mul_le_mul_of_nonneg_right hCR hL)
    _ = C * ((eLpNorm u 2 (volume.restrict (ball a R))).toReal + L) := by rw [mul_add]

end CriticalPoint
