module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic

/-! The invariance of the planar weighted Dirichlet estimate under the dilation in §6.2. -/

public section
open Set MeasureTheory
open scoped Pointwise
namespace CriticalPoint

/-- In two dimensions the two factors of the dilation radius in the squared
differential cancel its area Jacobian. This identity also keeps the original
regular set and the translation of the scalar weight. -/
theorem weighted_dirichlet_dilate (Ω : Set ℂ) (v a : ℂ → ℝ) (h : ℝ → ℝ)
    {R : ℝ} (hR : 0 < R) (m : ℝ) :
    (∫ x in (fun z : ℂ ↦ R • z) ⁻¹' Ω, h (v (R • x) - m) * a (R • x) *
      ‖fderiv ℝ (fun z : ℂ ↦ v (R • z) - m) x‖ ^ 2) =
      ∫ x in Ω, h (v x - m) * a x * ‖fderiv ℝ v x‖ ^ 2 := by
  let S := (fun z : ℂ ↦ R • z) ⁻¹' Ω
  have hS : R • S = Ω := by
    ext x
    rw [mem_smul_set_iff_inv_smul_mem₀ hR.ne']
    change R • (R⁻¹ • x) ∈ Ω ↔ x ∈ Ω
    rw [smul_inv_smul₀ hR.ne']
  let F := fun x ↦ h (v x - m) * a x * ‖fderiv ℝ v x‖ ^ 2
  calc
    _ = ∫ x in S, R ^ 2 * F (R • x) := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [fderiv_sub_const, fderiv_comp_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
      dsimp only [F]
      ring
    _ = _ := by
      rw [integral_const_mul, Measure.setIntegral_comp_smul_of_pos volume F S hR,
        Complex.finrank_real_complex, hS, smul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hR.ne'), one_mul]

/-- Equation (6.5) for the true dilated eigenfunction. With amplitude
`b = exp (-m/2)`, its energy is `b² E(Rx)` and its regular set is the
inverse image of the regular set of `U`. The logarithmic representative
`v(Rx)-m` is valid on this set even if the energy vanishes elsewhere. -/
theorem weighted_dilated_energy_le (U v : ℂ → ℝ) (hU : Differentiable ℝ U)
    {R b : ℝ} (hR : 0 < R) (hb : 0 < b) (m C : ℝ) (h : ℝ → ℝ)
    (hbound : (∫ z in {x | fderiv ℝ U x ≠ 0},
      h (v z - m) * ((U z ^ 2 + ‖fderiv ℝ U z‖ ^ 2) / ‖fderiv ℝ U z‖ ^ 2) *
        ‖fderiv ℝ v z‖ ^ 2) ≤ C * ∫ t, h (t - m)) :
    let u := fun z : ℂ ↦ (b / R) * U (R • z)
    let w := fun z : ℂ ↦ v (R • z) - m
    (∫ z in {x | fderiv ℝ u x ≠ 0},
      h (w z) * ((R ^ 2 * u z ^ 2 + ‖fderiv ℝ u z‖ ^ 2) / ‖fderiv ℝ u z‖ ^ 2) *
        ‖fderiv ℝ w z‖ ^ 2) ≤ C * ∫ t, h t := by
  let u := fun z : ℂ ↦ (b / R) * U (R • z)
  have hd (x : ℂ) : fderiv ℝ u x = b • fderiv ℝ U (R • x) := by
    have hdiff : DifferentiableAt ℝ (fun z : ℂ ↦ U (R • z)) x :=
      (hU (R • x)).comp x (differentiableAt_id.const_smul R)
    rw [show u = (fun z : ℂ ↦ (b / R) * U (R • z)) from rfl, fderiv_const_mul hdiff,
      fderiv_comp_smul, smul_smul, div_mul_cancel₀ _ hR.ne']
  let Ω := {x | fderiv ℝ U x ≠ 0}
  have hreg : {x | fderiv ℝ u x ≠ 0} = (fun z : ℂ ↦ R • z) ⁻¹' Ω := by
    ext x
    simp [hd, Ω, hb.ne']
  let a := fun z ↦ (U z ^ 2 + ‖fderiv ℝ U z‖ ^ 2) / ‖fderiv ℝ U z‖ ^ 2
  have ha (z : ℂ) : (R ^ 2 * u z ^ 2 + ‖fderiv ℝ u z‖ ^ 2) / ‖fderiv ℝ u z‖ ^ 2 =
      a (R • z) := by
    rw [hd, norm_smul, Real.norm_eq_abs, abs_of_pos hb, mul_pow b]
    change (R ^ 2 * ((b/R) * U (R • z)) ^ 2 + b ^ 2 * ‖fderiv ℝ U (R • z)‖ ^ 2) /
      (b ^ 2 * ‖fderiv ℝ U (R • z)‖ ^ 2) = _
    have he : R ^ 2 * ((b/R) * U (R • z)) ^ 2 = b ^ 2 * U (R • z) ^ 2 := by
      field_simp
    rw [he, ← mul_add, mul_div_mul_left _ _ (pow_ne_zero 2 hb.ne')]
  change (∫ z in {x | fderiv ℝ u x ≠ 0}, h (v (R • z) - m) *
    ((R ^ 2 * u z ^ 2 + ‖fderiv ℝ u z‖ ^ 2) / ‖fderiv ℝ u z‖ ^ 2) *
    ‖fderiv ℝ (fun y : ℂ ↦ v (R • y) - m) z‖ ^ 2) ≤ _
  rw [hreg]
  simp_rw [ha, weighted_dirichlet_dilate Ω v a h hR m]
  simpa only [sub_eq_add_neg, integral_add_right_eq_self, Ω, a] using hbound

end CriticalPoint
