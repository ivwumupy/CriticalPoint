module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Module

/-!
# Commutation of the conformal connection correction in dimension two

For a real inner-product space with an orthonormal basis indexed by `Fin 2`,
let `conformalCorrection G v w = ⟪G,v⟫ w + ⟪G,w⟫ v - ⟪v,w⟫ G`.
For fixed `G`, the two correction operators belonging to any directions `v,w`
commute on every vector. The supplied orthonormal basis uses exactly the
caller's inner product and norm. No orientation, nonzero vector, normal frame,
separate dimension assumption, or replacement metric is used.

Expand `G,v,w,z` in this genuine two-vector orthonormal basis. Inner-product
bilinearity and orthonormality reduce the nested correction identity to scalar
polynomial identities. Equivalently, the correction matrices all have the form
`a I + b J` for the same quarter-turn matrix; no choice of orientation or such
matrix is needed in the implementation.

This is the quadratic cancellation in the actual conformal surface-curvature
calculation underlying the curvature-invariant perturbations cited by Gu–Yau,
`critical-points.pdf`, p. 2. Substituting the actual tangent vector
`G = (2ρ)⁻¹ grad ρ` gives the correction of the actual conformal connection.
Connection comparison, differentiation, and curvature transformation are
separate geometric results, not assumptions or conclusions of this algebra.
-/

@[expose] public section

noncomputable section
namespace CriticalPoint
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The literal pointwise conformal connection correction for a fixed vector `G`. -/
def conformalCorrection (G v w : E) : E :=
  inner ℝ G v • w + inner ℝ G w • v - inner ℝ v w • G

private lemma conformalCorrection_basis_expansion
    (b : OrthonormalBasis (Fin 2) ℝ E) (u : E) :
    u = inner ℝ (b 0) u • b 0 + inner ℝ (b 1) u • b 1 := by
  simpa only [Fin.sum_univ_two] using (b.sum_repr' u).symm

/-- In the same actual two-dimensional inner product, all correction directions commute. -/
theorem conformalCorrection_commute (b : OrthonormalBasis (Fin 2) ℝ E)
    (G v w z : E) :
    conformalCorrection G v (conformalCorrection G w z) =
      conformalCorrection G w (conformalCorrection G v z) := by
  rw [conformalCorrection_basis_expansion b G, conformalCorrection_basis_expansion b v,
    conformalCorrection_basis_expansion b w, conformalCorrection_basis_expansion b z]
  simp only [conformalCorrection, inner_add_left, inner_add_right,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right, b.inner_eq_ite]
  norm_num
  module

end CriticalPoint
