module

public import CriticalPoint.Analysis.PlanarDilationDivergencePointwise
public import CriticalPoint.Analysis.PlanarDilationDivergenceLocal
import CriticalPoint.Analysis.PlanarEnergyCutoff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic

/-! Compact tests for the divergence in Corollary 3.2 on the whole plane. -/

public section
open MeasureTheory Set
open scoped ContDiff
namespace CriticalPoint

/-- Weak row divergence including the zero set of the energy. The two
integrability hypotheses are local to the support of the given test. -/
theorem planarWeightedComplement_ibp {u ψ : ℂ → ℝ} (hu : ContDiff ℝ ∞ u)
    (R : ℝ) (i : Fin 2) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hD : Integrable (fun x ↦ ψ x * planarWeightedComplementDiv u R i x))
    (hL : Integrable (fun x ↦ |ψ x| *
      ‖fderiv ℝ (fun y ↦ Real.log (R^2 * u y^2 + ‖fderiv ℝ u y‖^2)) x‖)) :
    (∑ j, ∫ x, planarWeightedComplementEntry u R i j x *
      fderiv ℝ ψ x (planarCoordinateAxis j)) = -(∫ x, ψ x * planarWeightedComplementDiv u R i x) := by
  let E := fun x ↦ R^2 * u x^2 + ‖fderiv ℝ u x‖^2
  have he : ContDiff ℝ ∞ E := by
    have hg := ((InnerProductSpace.toDual ℝ ℂ).symm.toContinuousLinearEquiv.contDiff.comp
      (hu.fderiv_right (m := ∞) (by simp))).norm_sq ℝ
    apply (contDiff_const.mul (hu.pow 2)).add
    simpa only [Function.comp_def, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      LinearIsometryEquiv.norm_map] using hg
  apply planar_divergence_across_energy_zeros he (fun z ↦ by dsimp [E]; positivity)
    _ _ _ (fun j ↦ planarWeightedComplementEntry_measurable hu R i j) (by norm_num : (0:ℝ) ≤ 2)
    (fun j ↦ planarWeightedComplementEntry_abs_le u R i j) _ _ hψ hc hD hL
  · intro x hx
    have h : fderiv ℝ u x = 0 := by
      by_contra h
      exact (add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg R) (sq_nonneg (u x)))
        (sq_pos_of_pos (norm_pos_iff.mpr h))).ne' hx
    simp [planarWeightedComplementDiv, planarWeightedComplementEntry, h]
  · intro τ hτ hcτ htτ
    exact (planarWeightedComplement_local_ibp hu R i hτ hcτ htτ).2

end CriticalPoint
