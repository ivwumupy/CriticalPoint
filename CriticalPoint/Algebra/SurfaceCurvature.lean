module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-!
# The Gauss form of surface curvature

Let `R` be a genuine curried continuous trilinear map on a real inner-product
space with an orthonormal basis `b` indexed by `Fin 2`. If `R` is alternating
in its first two arguments and metric-skew in its last two pairing slots, then
`R(v,w)z = K * (⟪w,z⟫ v - ⟪v,z⟫ w)`, where the scalar coefficient is exactly
`K = ⟪R(b 0,b 1)(b 1), b 0⟫`.

The basis supplies dimension two. There is no additional Bianchi identity,
orientation, completeness, finrank, curvature classification, or Gauss/trace
formula hypothesis. The positive-coefficient convention is
`R(b 0,b 1)(b 1) = K • b 0`, matching the standard-sign Levi-Civita curvature.

Alternation kills the diagonal first-argument pairs. Metric skewness makes the
diagonal coefficients of `R(b 0,b 1)` vanish and identifies its remaining
coefficient as `-K`; thus it sends `b 0` to `-K • b 1` and `b 1` to `K • b 0`.
Expand all three input vectors in the orthonormal basis, use the actual map's
trilinearity, and normalize the resulting scalar/module identity.

Source: the two-dimensional curvature algebra underlying the Gaussian-curvature
term in Gu–Yau, `critical-points.pdf`, §2 and its Bochner formula.
This supplies independent pointwise algebra for the actual curvature tensor;
it does not assume that tensor's classification or prove the Bochner identity.
-/

@[expose] public section

noncomputable section
namespace CriticalPoint
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma two_basis_expansion (b : OrthonormalBasis (Fin 2) ℝ E) (u : E) :
    u = inner ℝ (b 0) u • b 0 + inner ℝ (b 1) u • b 1 := by
  simpa only [Fin.sum_univ_two] using (b.sum_repr' u).symm

/-- In real dimension two, alternating metric-skew curvature has the standard Gauss form. -/
theorem surface_curvature_eq_gauss_form
    (b : OrthonormalBasis (Fin 2) ℝ E)
    (R : E →L[ℝ] E →L[ℝ] E →L[ℝ] E)
    (hanti : ∀ v w z : E, R v w z = -R w v z)
    (hskew : ∀ v w z t : E,
      inner ℝ (R v w z) t = -inner ℝ z (R v w t))
    (v w z : E) :
    R v w z = inner ℝ (R (b 0) (b 1) (b 1)) (b 0) •
      (inner ℝ w z • v - inner ℝ v z • w) := by
  let K : ℝ := inner ℝ (R (b 0) (b 1) (b 1)) (b 0)
  have hdiag (a c : E) : R a a c = 0 := by
    have h2 : (2 : ℝ) • R a a c = 0 := by
      simpa only [two_smul, add_neg_cancel] using
        congrArg (fun q : E ↦ R a a c + q) (hanti a a c)
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hK : inner ℝ (b 0) (R (b 0) (b 1) (b 1)) = K :=
    real_inner_comm _ _
  have h00 : inner ℝ (b 0) (R (b 0) (b 1) (b 0)) = 0 := by
    have h := hskew (b 0) (b 1) (b 0) (b 0)
    rw [real_inner_comm (b 0) (R (b 0) (b 1) (b 0))] at h
    linarith
  have h11 : inner ℝ (b 1) (R (b 0) (b 1) (b 1)) = 0 := by
    have h := hskew (b 0) (b 1) (b 1) (b 1)
    rw [real_inner_comm (b 1) (R (b 0) (b 1) (b 1))] at h
    linarith
  have h10 : inner ℝ (b 1) (R (b 0) (b 1) (b 0)) = -K := by
    simpa only [real_inner_comm (R (b 0) (b 1) (b 0)) (b 1), hK] using
      hskew (b 0) (b 1) (b 0) (b 1)
  have hR0 : R (b 0) (b 1) (b 0) = (-K) • b 1 := by
    simpa only [Fin.sum_univ_two, h00, h10, zero_smul, zero_add] using
      (b.sum_repr' (R (b 0) (b 1) (b 0))).symm
  have hR1 : R (b 0) (b 1) (b 1) = K • b 0 := by
    simpa only [Fin.sum_univ_two, hK, h11, zero_smul, add_zero] using
      (b.sum_repr' (R (b 0) (b 1) (b 1))).symm
  change R v w z = K • (inner ℝ w z • v - inner ℝ v z • w)
  rw [two_basis_expansion b v, two_basis_expansion b w, two_basis_expansion b z]
  simp [map_add, map_smul, add_apply, smul_apply, hdiag, hanti (b 1) (b 0), hR0, hR1,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, b.inner_eq_ite]
  module

end CriticalPoint
