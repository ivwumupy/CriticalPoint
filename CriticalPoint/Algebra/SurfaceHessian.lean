module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Two-dimensional Hessian identities

The Cayley–Hamilton identity for a real two-by-two matrix and the squared
Frobenius norm identity for a symmetric matrix are proved by expanding their
entries. When the trace is `-lam * u`, Cayley–Hamilton gives
`(H + lam * u * I) * H = -det(H) * I`, the cancellation in the energy formula.

Source: Gu–Yau, `critical-points.pdf`, equation (2.1) and equation (2.4), pp. 2–3.
Matrices are interpreted in an orthonormal frame; the analytic Bochner formula
and divergence identity are separate prerequisites, not assumed here.
-/

@[expose] public section

namespace CriticalPoint
open Matrix

def frobeniusSq (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ∑ i, ∑ j, A i j ^ 2

theorem cayley_hamilton_fin_two (A : Matrix (Fin 2) (Fin 2) ℝ) :
    A * A - A.trace • A + A.det • (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.trace, Matrix.diag, Matrix.det_fin_two,
      Fin.sum_univ_two] <;> ring

theorem frobeniusSq_eq_trace_sq_sub_two_det
    (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.IsSymm) :
    frobeniusSq A = A.trace ^ 2 - 2 * A.det := by
  have hsym : A 1 0 = A 0 1 := congrFun (congrFun hA 0) 1
  simp only [frobeniusSq, Fin.sum_univ_two, Matrix.trace, Matrix.diag,
    Matrix.det_fin_two, hsym]
  ring

theorem shifted_hessian_mul (A : Matrix (Fin 2) (Fin 2) ℝ)
    (lam u : ℝ) (htrace : A.trace = -lam * u) :
    (A + (lam * u) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * A =
      (-A.det) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have h := cayley_hamilton_fin_two A
  rw [htrace] at h
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]
  have hneg : (-lam * u) • A = -(lam * u) • A := by rw [neg_mul]
  rw [hneg, neg_smul, sub_neg_eq_add] at h
  exact eq_neg_of_add_eq_zero_left h |>.trans (neg_smul A.det 1).symm

end CriticalPoint
