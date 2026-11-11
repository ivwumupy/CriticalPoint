module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Actual positive operator factors with quantitative bounds

For a symmetric operator `A` on the supplied finite-dimensional real Hilbert
space, the original coercivity bound `c ‖v‖² ≤ ⟪A v,v⟫`, with `c > 0`, and the
operator norm bound `‖A‖ ≤ L` produce an actual continuous linear equivalence
`T` satisfying `A = T ∘ T†`. Its operator norm is at most `sqrt L`, its inverse
norm at most `1 / sqrt c`, and its absolute determinant lies between
`(sqrt c)^finrank` and `(sqrt L)^finrank`. In real dimension two these are the
bounds `c ≤ |det T| ≤ L`. No supplied factor, diagonalization, or replacement
inner product is used, and the statement also covers the zero-dimensional case.

The proof uses the native real spectral theorem. On its actual orthonormal
eigenbasis the original bounds imply `c ≤ λᵢ ≤ L`; multiplying the basis vectors
by `sqrt λᵢ` defines the square root. The native adjoint is characterized on that
basis, and composing the square root with itself recovers the original `A`.
Coercivity proves injectivity, and finite dimension supplies the actual inverse.
The adjoint-composition norm identity proves the forward norm bound. The
original quadratic inequality, evaluated at the inverse image, gives the
inverse norm bound. The actual determinant is the product of the positive
square roots, so finite-product comparison proves both determinant bounds.

This is the standard positive-definite change of variables behind constant
coefficient anisotropic elliptic estimates. It supplies the actual real-linear
coordinate transformation used by the anisotropic Newtonian-gradient
representation and subsequent quantitative chart regularity estimates in the
analytic development of Gu–Yau, `critical-points.pdf`, Theorem 1.2. All norms,
adjoints, and determinants refer to the original Hilbert structure; no surface
metric is replaced by Euclidean data.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Module

noncomputable section
namespace CriticalPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

private def basisDiagonal {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) (d : Fin n → ℝ) : E →ₗ[ℝ] E :=
  b.toBasis.constr ℝ (fun i ↦ d i • b i)

omit [FiniteDimensional ℝ E] in
private theorem basisDiagonal_apply {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E)
    (d : Fin n → ℝ) (i : Fin n) : basisDiagonal b d (b i) = d i • b i := by
  exact b.toBasis.constr_basis ℝ _ i

private theorem basisDiagonal_adjoint {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E)
    (d : Fin n → ℝ) : (basisDiagonal b d).adjoint = basisDiagonal b d := by
  symm
  apply (LinearMap.eq_adjoint_iff_basis b.toBasis b.toBasis _ _).mpr
  intro i j
  simp only [b.coe_toBasis, basisDiagonal_apply, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, b.inner_eq_ite]
  split_ifs with hij <;> simp [hij]

omit [FiniteDimensional ℝ E] in
private theorem basisDiagonal_det {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E)
    (d : Fin n → ℝ) : LinearMap.det (basisDiagonal b d) = ∏ i, d i := by
  rw [← LinearMap.det_toMatrix b.toBasis]
  have hm : LinearMap.toMatrix b.toBasis b.toBasis (basisDiagonal b d) = Matrix.diagonal d := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [LinearMap.toMatrix_apply, basisDiagonal_apply]
    · simp [LinearMap.toMatrix_apply, basisDiagonal_apply, hij]
  rw [hm, Matrix.det_diagonal]

/-- A coercive symmetric operator on the original finite-dimensional real
Hilbert space admits an actual continuous-linear-equivalence factor `T T†`,
with square-root operator/inverse bounds and sharp absolute determinant bounds.
No factor, auxiliary metric, or spectral estimates are supplied as hypotheses. -/
theorem exists_positive_operator_factor (A : E →L[ℝ] E)
    (hA : A.toLinearMap.IsSymmetric) {c L : ℝ} (hc : 0 < c)
    (hcoerce : ∀ v : E, c * ‖v‖ ^ 2 ≤ inner ℝ (A v) v) (hL : ‖A‖ ≤ L) :
    ∃ T : E ≃L[ℝ] E,
      A = T.toContinuousLinearMap.comp T.toContinuousLinearMap.adjoint ∧
      ‖T.toContinuousLinearMap‖ ≤ Real.sqrt L ∧
      ‖T.symm.toContinuousLinearMap‖ ≤ (Real.sqrt c)⁻¹ ∧
      (Real.sqrt c) ^ Module.finrank ℝ E ≤ |LinearMap.det T.toLinearMap| ∧
      |LinearMap.det T.toLinearMap| ≤ (Real.sqrt L) ^ Module.finrank ℝ E := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  let n := Module.finrank ℝ E
  let b : OrthonormalBasis (Fin n) ℝ E := hA.eigenvectorBasis rfl
  let ev : Fin n → ℝ := hA.eigenvalues rfl
  have hev_apply (i : Fin n) : A (b i) = ev i • b i := hA.apply_eigenvectorBasis rfl i
  have hevlo (i : Fin n) : c ≤ ev i := by
    simpa only [hev_apply, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
      b.norm_eq_one, one_pow, mul_one] using hcoerce (b i)
  have hevhi (i : Fin n) : ev i ≤ L := by
    have hn : ‖A (b i)‖ ≤ L := by
      simpa only [b.norm_eq_one, mul_one] using (A.le_opNorm (b i)).trans
        (mul_le_mul_of_nonneg_right hL (norm_nonneg (b i)))
    rw [hev_apply, norm_smul, b.norm_eq_one, mul_one, Real.norm_eq_abs,
      abs_of_pos (hc.trans_le (hevlo i))] at hn
    exact hn
  let D : E →ₗ[ℝ] E := basisDiagonal b (fun i ↦ Real.sqrt (ev i))
  let S : E →L[ℝ] E := D.toContinuousLinearMap
  have hS_basis (i : Fin n) : S (b i) = Real.sqrt (ev i) • b i := basisDiagonal_apply b _ i
  have hSadj : S.adjoint = S := by
    apply ContinuousLinearMap.coe_injective
    rw [← ContinuousLinearMap.adjoint_toLinearMap]
    exact basisDiagonal_adjoint b _
  have hSsq : S.comp S = A := by
    apply ContinuousLinearMap.coe_injective
    apply b.toBasis.ext
    intro i
    simp only [ContinuousLinearMap.toLinearMap_comp, LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe, b.coe_toBasis]
    rw [hS_basis, map_smul, hS_basis, smul_smul,
      Real.mul_self_sqrt (hc.le.trans (hevlo i)), hev_apply]
  have hAinj : Function.Injective A := by
    apply (LinearMap.ker_eq_bot).mp
    apply (Submodule.eq_bot_iff _).mpr
    intro v hv
    have hv0 : A v = 0 := hv
    have he := hcoerce v
    rw [hv0, inner_zero_left] at he
    by_contra hvne
    have hpos : 0 < c * ‖v‖ ^ 2 := mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hvne))
    exact (not_lt_of_ge he) hpos
  have hSinj : Function.Injective S := by
    intro x y hxy
    apply hAinj
    have he := congrArg S hxy
    simpa only [← ContinuousLinearMap.comp_apply, hSsq] using he
  let T : E ≃L[ℝ] E :=
    (LinearEquiv.ofBijective D ⟨hSinj, LinearMap.injective_iff_surjective.mp hSinj⟩).toContinuousLinearEquiv
  have hT : T.toContinuousLinearMap = S := rfl
  have hfactor : A = T.toContinuousLinearMap.comp T.toContinuousLinearMap.adjoint := by
    rw [hT, hSadj]
    exact hSsq.symm
  have hTnorm : ‖T.toContinuousLinearMap‖ ≤ Real.sqrt L := by
    have hN : ‖S‖ ^ 2 = ‖A‖ := by
      rw [pow_two, ← ContinuousLinearMap.norm_adjoint_comp_self, hSadj, hSsq]
    rw [hT]
    exact Real.le_sqrt_of_sq_le (hN.le.trans hL)
  have hInv : ‖T.symm.toContinuousLinearMap‖ ≤ (Real.sqrt c)⁻¹ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    have he := hcoerce (T.symm v)
    have hid : inner ℝ (A (T.symm v)) (T.symm v) = ‖v‖ ^ 2 := by
      have hAs : A = S.adjoint.comp S := by rw [hSadj, hSsq]
      rw [hAs, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
        real_inner_self_eq_norm_sq]
      have hTv : S (T.symm v) = v := by
        change T (T.symm v) = v
        exact T.apply_symm_apply v
      rw [hTv]
    rw [hid] at he
    have hs : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
    have hsq : Real.sqrt c * ‖T.symm v‖ ≤ ‖v‖ := by
      nlinarith [Real.sq_sqrt hc.le, norm_nonneg (T.symm v), norm_nonneg v]
    change ‖T.symm v‖ ≤ (Real.sqrt c)⁻¹ * ‖v‖
    rw [inv_mul_eq_div]
    exact (le_div_iff₀ hs).mpr (by simpa only [mul_comm] using hsq)
  have hdet : LinearMap.det T.toLinearMap = ∏ i, Real.sqrt (ev i) := basisDiagonal_det b _
  have hdetnonneg : 0 ≤ LinearMap.det T.toLinearMap := by
    rw [hdet]
    exact Finset.prod_nonneg fun i _ ↦ Real.sqrt_nonneg _
  refine ⟨T, hfactor, hTnorm, hInv, ?_, ?_⟩
  · rw [abs_of_nonneg hdetnonneg, hdet]
    calc
      _ = ∏ i : Fin n, Real.sqrt c := by simp [n]
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ Real.sqrt_nonneg _)
        (fun i _ ↦ Real.sqrt_le_sqrt (hevlo i))
  · rw [abs_of_nonneg hdetnonneg, hdet]
    calc
      _ ≤ ∏ i : Fin n, Real.sqrt L := Finset.prod_le_prod₀
        (fun _ _ ↦ Real.sqrt_nonneg _) (fun i _ ↦ Real.sqrt_le_sqrt (hevhi i))
      _ = _ := by simp [n]

end CriticalPoint
