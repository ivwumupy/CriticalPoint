module

public import CriticalPoint.Geometry.EnergyDifferential
public import CriticalPoint.Geometry.Hessian

/-!
# The Riemannian gradient of energy

For a smooth real function, the gradient of `‖gradient u‖² + lam * u²` is
`2 • (hessian u (gradient u) + (lam * u) • gradient u)`. This is the actual
geometric identity in Gu–Yau, `critical-points.pdf`, §2.1, Eq. (2.3), not a
matrix substitute. Neither an eigenfunction equation nor positivity of `lam`
is needed for this first derivative formula.

Pair the proposed vector identity with an arbitrary tangent vector. Metric
duality turns its left side into the already proved scalar energy differential.
Self-adjointness of the actual Levi-Civita Hessian moves the test vector to
the second slot; bilinearity of the real inner product finishes the proof.
This connects the differential and self-adjointness prerequisites used in
the subsequent two-dimensional energy-divergence calculation.
-/

@[expose] public section

open Bundle
open scoped Manifold ContDiff

namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

omit [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private lemma gradient_inner (u : M → ℝ) (x : M) (v : TangentSpace model x) :
    inner ℝ (gradient u x) v = mvfderiv model u x v := by
  exact InnerProductSpace.toDual_symm_apply

/-- The geometric energy-gradient identity, without an eigenfunction hypothesis. -/
theorem gradient_energy (u : M → ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u)
    (lam : ℝ) (x : M) :
    gradient (fun y ↦ energy lam (u y) (gradient u y)) x =
      (2 : ℝ) • (hessian u x (gradient u x) + (lam * u x) • gradient u x) := by
  apply ext_inner_right ℝ
  intro v
  rw [gradient_inner, mvfderiv_energy u hu]
  simp only [inner_smul_left, inner_add_left, RCLike.conj_to_real]
  rw [hessian_inner_comm u hu, ← real_inner_comm (hessian u x (gradient u x)), gradient_inner]
  ring

end CriticalPoint
