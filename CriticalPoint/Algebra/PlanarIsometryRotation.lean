module

public import CriticalPoint.Geometry.GradientAngularFlux
public import CriticalPoint.Algebra.OrthonormalAreaTransfer
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.FinCases

/-!
# Quarter-turns in arbitrary isometric plane coordinates

The coordinate determinant of a real linear isometry between ordered
orthonormal bases has absolute value one. The area-transfer identity then
shows that the isometry intertwines their quarter-turns up to that fixed sign.
For a plane-to-complex isometry this identifies the tangent to the literal
circle parametrization, whose derivative is proved directly by the chain rule.
-/

public section
noncomputable section
open scoped BigOperators
namespace CriticalPoint

section Algebra
variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Two positive quarter-turns negate the original vector. -/
theorem frameRotation_sq (b : OrthonormalBasis (Fin 2) ℝ V) (v : V) :
    frameRotation b (frameRotation b v) = -v := by
  rw [frameRotation_apply b v, map_sub, map_smul, map_smul,
    frameRotation_one, frameRotation_zero]
  have h := b.sum_repr' v
  simp only [Fin.sum_univ_two] at h
  conv_rhs => rw [← h]
  module

/-- An isometry has coordinate determinant of absolute value one. -/
theorem abs_det_orthonormalCoordinateMatrix_isometry
    (b : OrthonormalBasis (Fin 2) ℝ V) (c : OrthonormalBasis (Fin 2) ℝ E)
    (J : E ≃ₗᵢ[ℝ] V) :
    |(orthonormalCoordinateMatrix b c J.toContinuousLinearEquiv.toContinuousLinearMap).det| = 1 := by
  rw [← sqrt_gramDet_linearMap]
  simp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe, J.inner_map_map, c.inner_eq_ite]
  norm_num [Matrix.det_fin_two]

/-- Isometries intertwine quarter-turns with their coordinate orientation sign. -/
theorem frameRotation_isometry (b : OrthonormalBasis (Fin 2) ℝ V)
    (c : OrthonormalBasis (Fin 2) ℝ E) (J : E ≃ₗᵢ[ℝ] V) (v : E) :
    frameRotation b (J v) =
      (orthonormalCoordinateMatrix b c J.toContinuousLinearEquiv.toContinuousLinearMap).det •
        J (frameRotation c v) := by
  let D := (orthonormalCoordinateMatrix b c J.toContinuousLinearEquiv.toContinuousLinearMap).det
  have h (w : E) : frameRotation b (J (frameRotation c w)) = -D • J w := by
    apply ext_inner_left ℝ
    intro z
    obtain ⟨t, rfl⟩ := J.surjective z
    have h := inner_linearMap_double_rotation b c
      J.toContinuousLinearEquiv.toContinuousLinearMap t w
    change inner ℝ (J t) (frameRotation b (J (frameRotation c w))) =
      -D * inner ℝ t w at h
    rw [real_inner_smul_right, J.inner_map_map]
    exact h
  have hh := h (frameRotation c v)
  rw [frameRotation_sq, map_neg, map_neg] at hh
  exact neg_injective (by simpa only [neg_smul] using hh)

end Algebra

/-- The standard complex-plane quarter-turn is multiplication by `I`. -/
theorem frameRotation_complex (v : ℂ) :
    frameRotation Complex.orthonormalBasisOneI v = Complex.I * v := by
  rw [frameRotation_apply]
  simp only [Complex.coe_orthonormalBasisOneI, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

/-- Any real plane-to-complex isometry intertwines the quarter-turns up to
one fixed sign. -/
theorem exists_sign_frameRotation_complex (J : Plane ≃ₗᵢ[ℝ] ℂ) :
    ∃ s : ℝ, |s| = 1 ∧ ∀ v : ℂ,
      frameRotation (EuclideanSpace.basisFun (Fin 2) ℝ) (J.symm v) =
        s • J.symm (Complex.I * v) := by
  refine ⟨(orthonormalCoordinateMatrix (EuclideanSpace.basisFun (Fin 2) ℝ)
    Complex.orthonormalBasisOneI J.symm.toContinuousLinearEquiv.toContinuousLinearMap).det,
    abs_det_orthonormalCoordinateMatrix_isometry _ _ J.symm, ?_⟩
  intro v
  simpa only [frameRotation_complex] using frameRotation_isometry
    (EuclideanSpace.basisFun (Fin 2) ℝ) Complex.orthonormalBasisOneI J.symm v

/-- Actual derivative of the centered circle in arbitrary isometric plane
coordinates. -/
theorem hasDerivAt_isometry_circle (J : Plane ≃ₗᵢ[ℝ] ℂ) (r t : ℝ) (z : Plane) :
    HasDerivAt (fun θ : ℝ ↦ J.symm (r • Complex.exp (θ * Complex.I)) + z)
      (r • J.symm (Complex.I * Complex.exp (t * Complex.I))) t := by
  have hd := (((hasDerivAt_id t).ofReal_comp.mul_const Complex.I).cexp).const_smul r
  have hJ := J.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hd
  have hh := hJ.add_const z
  simpa only [Complex.ofReal_one, one_mul, map_smul, mul_comm (Complex.exp _),
    Function.comp_apply, Pi.smul_apply, id_eq,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe] using hh

end CriticalPoint
