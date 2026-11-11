module

public import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Tactic

/-! Linear holonomy of the complete oriented flat surface in §5.4. -/

public section
open Complex
namespace CriticalPoint

/-- A fixed-point-free orientation-preserving affine isometry of the
Euclidean plane has identity linear part. Thus all constant vectors, in
particular either unit vector in the kernel of the lifted projection, are
invariant under every nonidentity deck transformation. -/
theorem linear_part_eq_id_of_free_oriented_isometry (L : ℂ ≃ₗᵢ[ℝ] ℂ) (b : ℂ)
    (hor : 0 < L.toLinearEquiv.toLinearMap.det)
    (hfree : ∀ z, L z + b ≠ z) : ∀ z, L z = z := by
  obtain ⟨a, rfl | rfl⟩ := linear_isometry_complex L
  · by_cases h : (a : ℂ) = 1
    · simp [rotation_apply, h]
    · exfalso
      apply hfree (b / (1 - a))
      rw [rotation_apply]
      field_simp [sub_ne_zero.mpr (Ne.symm h)]
      ring
  · change 0 < (((rotation a).toLinearEquiv.toLinearMap).comp
      conjLIE.toLinearEquiv.toLinearMap).det at hor
    rw [LinearMap.det_comp, det_rotation, det_conjLIE] at hor
    norm_num at hor

end CriticalPoint
