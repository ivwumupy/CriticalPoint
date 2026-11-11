module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! The projection cancellation in Gu–Yau's transverse rigidity argument. -/

public section
open Matrix
namespace CriticalPoint

/-- Since the complementary projection kills the projected gradient, the
two divergence identities force the gradient itself into the range of `Q`. -/
theorem projection_fixes_gradient_of_transverse_balance
    (Q W : Matrix (Fin 2) (Fin 2) ℝ) (g d : Fin 2 → ℝ) {c : ℝ} (hc : c ≠ 0)
    (hQ : Q * Q = Q)
    (hW : ∀ i j, W i j = c * ((if i = j then 1 else 0) - Q i j))
    (hd : ∀ i, d i = c * ∑ j, Q i j * g j)
    (ht : ∀ i, ∑ j, W i j * g j = -2 * ∑ j, ((if i = j then 1 else 0) - Q i j) * d j) :
    ∀ i, ∑ j, Q i j * g j = g i := by
  have hW' : W = c • (1-Q) := by
    ext i j
    simpa only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul] using hW i j
  have hd' : d = c • (Q *ᵥ g) := funext hd
  have ht' : W *ᵥ g = (-2 : ℝ) • ((1-Q) *ᵥ d) := by
    ext i
    simpa only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Matrix.sub_apply,
      Matrix.one_apply] using ht i
  have hzero : (1-Q) * Q = 0 := by rw [Matrix.sub_mul,Matrix.one_mul,hQ,sub_self]
  rw [hW',hd',Matrix.smul_mulVec,Matrix.mulVec_smul,Matrix.mulVec_mulVec,hzero,Matrix.zero_mulVec,
    smul_zero,smul_zero] at ht'
  have h := (smul_eq_zero.mp ht').resolve_left hc
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,sub_eq_zero] at h
  exact congrFun h.symm

end CriticalPoint
