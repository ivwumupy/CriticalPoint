module

public import CriticalPoint.Algebra.SurfaceHessian
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The intrinsic shifted Hessian identity

On a two-dimensional real vector space, an endomorphism with trace
`-lam * u` satisfies `(A + (lam * u) • id) ∘ A = (-det A) • id`.
Both determinant and trace are the canonical, basis-independent linear-map
operations. No inner product, symmetry, or positivity hypothesis is needed.

Choose a basis indexed by `Fin 2`. Its matrix algebra equivalence preserves
composition, addition, scalar multiplication, and the identity; canonical
trace and determinant agree with those of the resulting matrix. Transport
the previously proved matrix Cayley–Hamilton cancellation through this
injective equivalence.

Source: Gu–Yau, `critical-points.pdf`, §2.1, Eq. (2.4). This connects the
matrix algebra to the actual tangent-space Hessian used in the geometric
energy-gradient pairing; it does not assume the analytic Bochner formula.
-/

@[expose] public section

namespace CriticalPoint
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- The two-dimensional trace cancellation for an actual linear endomorphism. -/
theorem shifted_endomorphism_comp (hdim : Module.finrank ℝ E = 2)
    (A : E →ₗ[ℝ] E) (lam u : ℝ) (htrace : LinearMap.trace ℝ E A = -lam * u) :
    (A + (lam * u) • LinearMap.id).comp A = (-LinearMap.det A) • LinearMap.id := by
  classical
  let b : Module.Basis (Fin 2) ℝ E := Module.finBasisOfFinrankEq ℝ E hdim
  let e := LinearMap.toMatrixAlgEquiv b
  apply e.injective
  have ht : (e A).trace = -lam * u := by
    simpa only [e, LinearMap.toMatrixAlgEquiv, AlgEquiv.ofLinearEquiv_apply] using
      (LinearMap.trace_eq_matrix_trace ℝ b A).symm.trans htrace
  have hd : (e A).det = LinearMap.det A := LinearMap.det_toMatrix b A
  simpa only [e, LinearMap.toMatrixAlgEquiv_comp, map_add, map_smul,
    LinearMap.toMatrixAlgEquiv_id, hd] using shifted_hessian_mul (e A) lam u ht

end CriticalPoint
