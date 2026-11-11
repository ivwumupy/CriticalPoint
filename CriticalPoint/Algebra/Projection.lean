module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The smooth auxiliary tensor in a gradient frame

At a regular point choose an orthonormal frame in which the gradient is
`(r,0)`. The eigenfunction trace equation writes the Hessian as
`[[a,b],[b,-a-lam*u]]`. Define the auxiliary tensor and logarithmic energy
gradient by the paper's formulas. Expanding entries and clearing the nonzero
denominators proves the tensor difference formula, trace one, and both
identities of Proposition 3.4 (squared Hilbert–Schmidt norm and action on
the logarithmic energy gradient).

Source: Gu–Yau, `critical-points.pdf`, §3.2 and Proposition 3.4, p. 9.
The orthonormal frame reduction is explicit; identifying these coordinates
with covariant derivatives in a surface chart remains a separate task.
-/

@[expose] public section

noncomputable section

namespace CriticalPoint
open Matrix

/-- The auxiliary tensor from §3.2, for a Hessian with trace `-lam*u`
and gradient `(r,0)`. The parameters a and b are Hessian entries. -/
def auxiliaryMatrix (lam u r a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (r ^ 2 + lam * u ^ 2)⁻¹ •
    (!![r ^ 2, 0; 0, 0] - u • !![a, b; b, -a - lam * u])

/-- The logarithmic energy gradient from equation (2.3). -/
def logEnergyGradient (lam u r a b : ℝ) : Fin 2 → ℝ :=
  (2 * r / (r ^ 2 + lam * u ^ 2)) • ![a + lam * u, b]

theorem auxiliary_sub_projection (lam u r a b : ℝ)
    (hr : r ≠ 0) (hE : r ^ 2 + lam * u ^ 2 ≠ 0) :
    auxiliaryMatrix lam u r a b - !![1, 0; 0, 0] =
      (-u / (2 * r)) •
        !![logEnergyGradient lam u r a b 0, logEnergyGradient lam u r a b 1;
          logEnergyGradient lam u r a b 1, -logEnergyGradient lam u r a b 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [auxiliaryMatrix, logEnergyGradient, Matrix.sub_apply, Matrix.smul_apply] <;>
    field_simp <;> ring

theorem trace_auxiliaryMatrix (lam u r a b : ℝ)
    (hE : r ^ 2 + lam * u ^ 2 ≠ 0) :
    auxiliaryMatrix lam u r a b 0 0 + auxiliaryMatrix lam u r a b 1 1 = 1 := by
  simp [auxiliaryMatrix]
  field_simp
  ring

theorem tracefree_matrix_norm_sq (x y c : ℝ) :
    (∑ i : Fin 2, ∑ j : Fin 2, (c • !![x, y; y, -x]) i j ^ 2) =
      2 * c ^ 2 * (x ^ 2 + y ^ 2) := by
  simp [Fin.sum_univ_two]
  ring

theorem tracefree_matrix_mulVec (x y c : ℝ) :
    (c • !![x, y; y, -x]) *ᵥ ![x, y] = ![c * (x ^ 2 + y ^ 2), 0] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- The squared Hilbert–Schmidt difference in Proposition 3.4. -/
theorem auxiliary_difference_norm_sq (lam u r a b : ℝ)
    (hr : r ≠ 0) (hE : r ^ 2 + lam * u ^ 2 ≠ 0) :
    (∑ i : Fin 2, ∑ j : Fin 2,
      ((auxiliaryMatrix lam u r a b - !![1, 0; 0, 0]) :
        Matrix (Fin 2) (Fin 2) ℝ) i j ^ 2) =
      u ^ 2 / (2 * r ^ 2) *
        ((logEnergyGradient lam u r a b 0) ^ 2 +
         (logEnergyGradient lam u r a b 1) ^ 2) := by
  rw [auxiliary_sub_projection lam u r a b hr hE, tracefree_matrix_norm_sq]
  field_simp

/-- The action of the tensor difference on the logarithmic energy gradient,
as in the second identity in Proposition 3.4. -/
theorem auxiliary_difference_apply (lam u r a b : ℝ)
    (hr : r ≠ 0) (hE : r ^ 2 + lam * u ^ 2 ≠ 0) :
    (auxiliaryMatrix lam u r a b - !![1, 0; 0, 0]) *ᵥ
      logEnergyGradient lam u r a b =
        (-u * ((logEnergyGradient lam u r a b 0) ^ 2 +
          (logEnergyGradient lam u r a b 1) ^ 2) / (2 * r ^ 2)) • ![r, 0] := by
  rw [auxiliary_sub_projection lam u r a b hr hE]
  have hv : logEnergyGradient lam u r a b =
      ![logEnergyGradient lam u r a b 0, logEnergyGradient lam u r a b 1] := by
    ext i
    fin_cases i <;> rfl
  conv_lhs => arg 2; rw [hv]
  rw [tracefree_matrix_mulVec]
  ext i
  fin_cases i <;> simp
  field_simp

end CriticalPoint
