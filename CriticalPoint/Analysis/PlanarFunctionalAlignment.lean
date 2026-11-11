module

public import CriticalPoint.Geometry.Surface
public import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic

/-!
# Orthogonal coordinates for a planar real functional

A nonzero continuous real linear functional on the Euclidean plane becomes a
positive multiple of complex real-part after a genuine real linear isometry.
The Riesz representative gives its axis; normalizing that vector defines a
complex rotation, and preservation of the inner product gives the formula.

This supplies the coordinate alignment used by the small-circle zero-count
lemma. No differentiability, manifold or eigenfunction hypothesis is needed.
-/

public section

open Complex InnerProductSpace

noncomputable section
namespace CriticalPoint

set_option backward.isDefEq.respectTransparency false in
private theorem exists_complex_functional_alignment (l : ℂ →L[ℝ] ℝ) (hl : l ≠ 0) :
    ∃ K : ℂ ≃ₗᵢ[ℝ] ℂ, ∃ a : ℝ, 0 < a ∧ ∀ z : ℂ, l (K z) = a * z.re := by
  let v : ℂ := (toDual ℝ ℂ).symm l
  have hv : v ≠ 0 := by
    intro h
    apply hl
    apply (toDual ℝ ℂ).symm.injective
    change (toDual ℝ ℂ).symm l = (toDual ℝ ℂ).symm 0
    rw [map_zero]
    exact h
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  let c : Circle := ⟨‖v‖⁻¹ • v, by
    change dist ((‖v‖⁻¹ : ℝ) • v) 0 = 1
    simpa only [dist_zero_right] using
      (show ‖(‖v‖⁻¹ : ℝ) • v‖ = 1 by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hn])⟩
  let K : ℂ ≃ₗᵢ[ℝ] ℂ := rotation c
  have hvK : v = ‖v‖ • K 1 := by
    change v = ‖v‖ • ((‖v‖⁻¹ • v) * 1)
    rw [mul_one, smul_smul, mul_inv_cancel₀ hn, one_smul]
  refine ⟨K, ‖v‖, norm_pos_iff.mpr hv, fun z ↦ ?_⟩
  calc
    l (K z) = inner ℝ v (K z) := toDual_symm_apply.symm
    _ = ‖v‖ * inner ℝ (K 1) (K z) := by
      conv_lhs => rw [hvK, real_inner_smul_left]
    _ = ‖v‖ * inner ℝ (1 : ℂ) z := by rw [K.inner_map_map]
    _ = ‖v‖ * z.re := by simp [real_inner_eq_re_inner, RCLike.inner_apply]

/-- A nonzero real functional on the Euclidean plane is a positive multiple of
real-part in suitable orthonormal complex coordinates. -/
theorem exists_planar_functional_alignment (l : Plane →L[ℝ] ℝ) (hl : l ≠ 0) :
    ∃ J : Plane ≃ₗᵢ[ℝ] ℂ, ∃ a : ℝ, 0 < a ∧
      l.comp J.symm.toContinuousLinearEquiv.toContinuousLinearMap = a • Complex.reCLM := by
  let J₀ : Plane ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  let lc : ℂ →L[ℝ] ℝ := l.comp J₀.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hlc : lc ≠ 0 := by
    intro h
    apply hl
    ext x
    have he := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L (J₀ x)) h
    simpa only [lc, ContinuousLinearMap.comp_apply,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousLinearEquiv.coe_coe, J₀.symm_apply_apply, zero_apply] using he
  obtain ⟨K, a, ha, hK⟩ := exists_complex_functional_alignment lc hlc
  refine ⟨J₀.trans K.symm, a, ha, ?_⟩
  ext z
  simpa only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.symm_trans,
    LinearIsometryEquiv.symm_symm, LinearIsometryEquiv.trans_apply,
    smul_apply, Complex.reCLM_apply, smul_eq_mul, lc] using hK z

end CriticalPoint
