module

public import CriticalPoint.Analysis.PlanarDilationTensorLimit
import Mathlib.Tactic

/-! The normalized planar gradient projections of Proposition 4.3. -/

public section
open MeasureTheory
open scoped ContDiff
namespace CriticalPoint

theorem planarGradientProjectionEntry_measurable {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u)
    (i j : Fin 2) : Measurable (planarGradientProjectionEntry u i j) := by
  have hd := hu.continuous_fderiv (by simp)
  have hc (k : Fin 2) := (hd.clm_apply (continuous_const (y := planarCoordinateAxis k))).measurable
  exact ((hc i).div hd.norm.measurable).mul ((hc j).div hd.norm.measurable)

/-- At a regular point the matrix of the gradient line is a symmetric
projection of trace one. -/
theorem planarGradientProjection_matrix {u : ℂ → ℝ} {z : ℂ} (hu : fderiv ℝ u z ≠ 0) :
    let P : Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦ planarGradientProjectionEntry u i j z
    P.IsSymm ∧ P.trace = 1 ∧ P * P = P := by
  intro P
  let d := fderiv ℝ u z
  let v (k : Fin 2) := d (planarCoordinateAxis k) / ‖d‖
  have unit : v 0 ^ 2 + v 1 ^ 2 = 1 := by
    simp [v, planarCoordinateAxis, div_pow, ← add_div, planar_differential_components_sq,
      norm_ne_zero_iff.mpr hu, d]
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    exact mul_comm (v j) (v i)
  · change (∑ i : Fin 2, v i * v i) = 1
    simpa [Fin.sum_univ_two, sq] using unit
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    change v i * v 0 * (v 0 * v j) + v i * v 1 * (v 1 * v j) = v i * v j
    linear_combination v i * v j * unit

/-- Each squared entry of a rank-one orthogonal projection is bounded by the
squared Frobenius norm, which equals its trace. -/
theorem projection_frobenius_entry_bounds (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (hQsym : Q.IsSymm) (hQtr : Q.trace = 1) (hQidem : Q * Q = Q) :
    ∀ i j, |Q i j| ≤ 1 := by
  have hrow (i : Fin 2) : (∑ j, Q i j ^ 2) = Q i i := by
    have h := congrFun (congrFun hQidem i) i
    rw [Matrix.mul_apply] at h
    convert h using 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hQsym.apply i j, sq, hQsym.apply j i]
  have hnorm : (∑ i, ∑ j, Q i j ^ 2) = 1 := by
    simpa only [hrow, Matrix.trace, Matrix.diag] using hQtr
  intro i j
  have h₁ : Q i j ^ 2 ≤ ∑ t, Q i t ^ 2 :=
    Finset.single_le_sum (f := fun t ↦ Q i t ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have h₂ : (∑ t, Q i t ^ 2) ≤ ∑ s, ∑ t, Q s t ^ 2 :=
    Finset.single_le_sum (f := fun s ↦ ∑ t, Q s t ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hsq : Q i j ^ 2 ≤ (1 : ℝ) ^ 2 := by simpa using h₁.trans (h₂.trans_eq hnorm)
  simpa only [abs_one] using sq_le_sq.mp hsq

end CriticalPoint
