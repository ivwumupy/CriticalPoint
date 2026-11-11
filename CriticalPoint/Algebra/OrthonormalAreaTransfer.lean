module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Orthonormal area and metric-density transfer in dimension two

The oriented area in an ordered orthonormal frame transforms by the literal
coordinate-matrix determinant. Its square is the Gram determinant. Consequently
the positive metric density is the absolute coordinate determinant, and pairing
a vector with a twice-rotated transported vector gives the signed density
transfer needed for a circular flux. No isometry assumption is imposed on the
coordinate map, and both inner products retain their original meanings.
-/

@[expose] public section

open scoped BigOperators
noncomputable section
namespace CriticalPoint
variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The actual matrix of a continuous linear map in two ordered orthonormal bases. -/
def orthonormalCoordinateMatrix (b : OrthonormalBasis (Fin 2) ℝ V)
    (c : OrthonormalBasis (Fin 2) ℝ E) (L : E →L[ℝ] V) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of (fun i j ↦ inner ℝ (b i) (L (c j)))

/-- Oriented area computed in an ordered metric orthonormal basis. -/
def orthonormalArea (b : OrthonormalBasis (Fin 2) ℝ V) (v w : V) : ℝ :=
  inner ℝ (b 0) v * inner ℝ (b 1) w - inner ℝ (b 1) v * inner ℝ (b 0) w

/-- Oriented area transforms by the coordinate determinant. -/
theorem orthonormalArea_linearMap (b : OrthonormalBasis (Fin 2) ℝ V)
    (c : OrthonormalBasis (Fin 2) ℝ E) (L : E →L[ℝ] V) (v w : E) :
    orthonormalArea b (L v) (L w) =
      (orthonormalCoordinateMatrix b c L).det * orthonormalArea c v w := by
  have hv : v = inner ℝ (c 0) v • c 0 + inner ℝ (c 1) v • c 1 := by
    simpa only [Fin.sum_univ_two] using (c.sum_repr' v).symm
  have hw : w = inner ℝ (c 0) w • c 0 + inner ℝ (c 1) w • c 1 := by
    simpa only [Fin.sum_univ_two] using (c.sum_repr' w).symm
  unfold orthonormalArea
  rw [Matrix.det_fin_two]
  simp only [orthonormalCoordinateMatrix,Matrix.of_apply]
  conv_lhs => rw [hv,hw]
  simp only [map_add,map_smul,inner_add_right,real_inner_smul_right]
  ring

/-- Oriented area is minus pairing with the positive quarter-turn. -/
theorem orthonormalArea_eq_neg_inner_rotation (b : OrthonormalBasis (Fin 2) ℝ V)
    (v w : V) : orthonormalArea b v w =
      -inner ℝ v (inner ℝ (b 0) w • b 1 - inner ℝ (b 1) w • b 0) := by
  simp only [orthonormalArea,inner_sub_right,real_inner_smul_right]
  rw [real_inner_comm v (b 0),real_inner_comm v (b 1)]
  ring

/-- Rotating the second area argument gives the metric inner product. -/
theorem orthonormalArea_rotation_right (b : OrthonormalBasis (Fin 2) ℝ V)
    (v w : V) : orthonormalArea b v
      (inner ℝ (b 0) w • b 1 - inner ℝ (b 1) w • b 0) = inner ℝ v w := by
  unfold orthonormalArea
  simp only [inner_sub_right,real_inner_smul_right,b.inner_eq_ite]
  norm_num
  have h := b.sum_inner_mul_inner v w
  simp only [Fin.sum_univ_two] at h
  rw [real_inner_comm (b 0) v,real_inner_comm (b 1) v] at h
  nlinarith [h]

/-- Quarter-turn pairing through an arbitrary linear map gains its determinant. -/
theorem inner_linearMap_double_rotation (b : OrthonormalBasis (Fin 2) ℝ V)
    (c : OrthonormalBasis (Fin 2) ℝ E) (L : E →L[ℝ] V) (v w : E) :
    inner ℝ (L v)
      (inner ℝ (b 0) (L (inner ℝ (c 0) w • c 1 - inner ℝ (c 1) w • c 0)) • b 1 -
        inner ℝ (b 1) (L (inner ℝ (c 0) w • c 1 - inner ℝ (c 1) w • c 0)) • b 0) =
      -(orthonormalCoordinateMatrix b c L).det * inner ℝ v w := by
  have h := orthonormalArea_linearMap b c L v
    (inner ℝ (c 0) w • c 1 - inner ℝ (c 1) w • c 0)
  rw [orthonormalArea_eq_neg_inner_rotation,orthonormalArea_rotation_right] at h
  linarith

/-- The two-coordinate formula for the original metric inner product. -/
theorem inner_eq_sum_coordinates (b : OrthonormalBasis (Fin 2) ℝ V) (v w : V) :
    inner ℝ v w = inner ℝ (b 0) v * inner ℝ (b 0) w +
      inner ℝ (b 1) v * inner ℝ (b 1) w := by
  have h := b.sum_inner_mul_inner v w
  simpa only [Fin.sum_univ_two,real_inner_comm v] using h.symm

/-- The Gram determinant of two vectors is their squared oriented area. -/
theorem gramDet_eq_orthonormalArea_sq (b : OrthonormalBasis (Fin 2) ℝ V)
    (v w : V) :
    inner ℝ v v * inner ℝ w w - inner ℝ v w * inner ℝ w v =
      orthonormalArea b v w ^ 2 := by
  rw [inner_eq_sum_coordinates b v v,inner_eq_sum_coordinates b w w,
    inner_eq_sum_coordinates b v w,inner_eq_sum_coordinates b w v]
  unfold orthonormalArea
  ring

/-- The metric Gram determinant of the transported frame is the squared
coordinate determinant. -/
theorem gramDet_linearMap_eq_det_sq (b : OrthonormalBasis (Fin 2) ℝ V)
    (c : OrthonormalBasis (Fin 2) ℝ E) (L : E →L[ℝ] V) :
    (Matrix.of (fun i j : Fin 2 ↦ inner ℝ (L (c i)) (L (c j)))).det =
      (orthonormalCoordinateMatrix b c L).det ^ 2 := by
  rw [Matrix.det_fin_two]
  change inner ℝ (L (c 0)) (L (c 0)) * inner ℝ (L (c 1)) (L (c 1)) -
    inner ℝ (L (c 0)) (L (c 1)) * inner ℝ (L (c 1)) (L (c 0)) = _
  rw [gramDet_eq_orthonormalArea_sq b]
  congr 1
  simp only [orthonormalArea,orthonormalCoordinateMatrix,Matrix.det_fin_two,Matrix.of_apply]
  ring

/-- A linear equivalence has nonzero coordinate determinant. -/
theorem orthonormalCoordinateMatrix_det_ne_zero (b : OrthonormalBasis (Fin 2) ℝ V)
    (c : OrthonormalBasis (Fin 2) ℝ E) (L : E ≃L[ℝ] V) :
    (orthonormalCoordinateMatrix b c L.toContinuousLinearMap).det ≠ 0 := by
  intro hz
  have h := orthonormalArea_linearMap b c L.toContinuousLinearMap
    (L.symm (b 0)) (L.symm (b 1))
  simp only [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.apply_symm_apply,
    hz,zero_mul,orthonormalArea,b.inner_eq_ite] at h
  norm_num at h

/-- The positive metric density is the absolute coordinate determinant. -/
theorem sqrt_gramDet_linearMap (b : OrthonormalBasis (Fin 2) ℝ V)
    (c : OrthonormalBasis (Fin 2) ℝ E) (L : E →L[ℝ] V) :
    Real.sqrt (Matrix.of (fun i j : Fin 2 ↦ inner ℝ (L (c i)) (L (c j)))).det =
      |(orthonormalCoordinateMatrix b c L).det| := by
  rw [gramDet_linearMap_eq_det_sq b c,Real.sqrt_sq_eq_abs]

/-- The quarter-turn pairing transfer written using the inverse coordinate map. -/
theorem inner_linearEquiv_double_rotation (b : OrthonormalBasis (Fin 2) ℝ V)
    (c : OrthonormalBasis (Fin 2) ℝ E) (L : E ≃L[ℝ] V) (v : V) (w : E) :
    inner ℝ v
      (inner ℝ (b 0) (L (inner ℝ (c 0) w • c 1 - inner ℝ (c 1) w • c 0)) • b 1 -
        inner ℝ (b 1) (L (inner ℝ (c 0) w • c 1 - inner ℝ (c 1) w • c 0)) • b 0) =
      -(orthonormalCoordinateMatrix b c L.toContinuousLinearMap).det * inner ℝ (L.symm v) w := by
  simpa only [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.apply_symm_apply] using
    inner_linearMap_double_rotation b c L.toContinuousLinearMap (L.symm v) w

/-- Density-weighted coordinate pairing equals the oriented double-rotation
pairing, with the actual sign of the coordinate determinant. -/
theorem sqrt_gramDet_mul_inner_inverse (b : OrthonormalBasis (Fin 2) ℝ V)
    (c : OrthonormalBasis (Fin 2) ℝ E) (L : E ≃L[ℝ] V) (v : V) (w : E) :
    Real.sqrt (Matrix.of (fun i j : Fin 2 ↦ inner ℝ (L (c i)) (L (c j)))).det *
        inner ℝ (L.symm v) w =
      -(|(orthonormalCoordinateMatrix b c L.toContinuousLinearMap).det| /
        (orthonormalCoordinateMatrix b c L.toContinuousLinearMap).det) *
      inner ℝ v
        (inner ℝ (b 0) (L (inner ℝ (c 0) w • c 1 - inner ℝ (c 1) w • c 0)) • b 1 -
          inner ℝ (b 1) (L (inner ℝ (c 0) w • c 1 - inner ℝ (c 1) w • c 0)) • b 0) := by
  have hn := orthonormalCoordinateMatrix_det_ne_zero b c L
  rw [inner_linearEquiv_double_rotation]
  have hs := sqrt_gramDet_linearMap b c L.toContinuousLinearMap
  simp only [ContinuousLinearEquiv.coe_coe] at hs
  rw [hs]
  field_simp

end CriticalPoint
