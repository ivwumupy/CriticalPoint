module

public import CriticalPoint.Geometry.EndomorphismDerivative
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Tactic.LinearCombination

/-!
# Metric-adjoint relations for the induced endomorphism derivative

Let `Q` be smooth in the actual tangent Hom bundle at `x`. If the constant
relation `inner (Q a) b = σ * inner a (Q b)` holds for all tangent vectors
throughout a genuine neighborhood of `x`, then the same relation holds for
`endomorphismDerivative Q x v`, for every tangent direction `v`. The real
constant `σ` is arbitrary; self-adjointness and skew-adjointness are the cases
`σ = 1` and `σ = -1`. The metric, tangent norms and connection are unchanged.
Only point-local smoothness of `Q` is required, and no regularity of a field
supplying the direction is needed.

Take actual smooth extensions of the two tangent arguments. Differentiating
the scalar neighborhood identity is legitimate by derivative locality. Actual
Levi-Civita metric compatibility expands the two pairings, and the induced
endomorphism product rule identifies their covariant-derivative terms. The
original relation at the center cancels the derivatives of both extensions.
No pointwise-only equality is differentiated and no eventual C∞ regularity is
inferred from C∞ regularity at the point.

Source role: differentiated Hessian symmetry in the curvature/Bochner calculus
of Gu–Yau, `critical-points.pdf`, §2, and differentiated skew-adjoint Killing
data for the invariant-preservation argument. Curvature contraction, finite-
type Killing integrability and the final paper theorems remain separate.
-/

@[expose] public section

open Bundle Filter
open scoped Manifold ContDiff Topology

noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]

private lemma endomorphismMetric_scalar_mvfderiv_congr
    {f g : M → ℝ} {x : M} (h : f =ᶠ[𝓝 x] g) :
    mvfderiv model f x = mvfderiv model g x := by
  unfold mvfderiv
  rw [h.mfderiv_eq (I := model) (I' := 𝓘(ℝ, ℝ))]
  rfl

variable [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

local instance endomorphismDerivativeMetricRelationC1 :
    IsContMDiffRiemannianBundle model 1 Plane (fun x : M ↦ TangentSpace model x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

local notation "∇" => CovariantDerivative.leviCivitaConnection model M

/-- A constant metric-adjoint relation on a neighborhood is preserved by the
actual induced endomorphism derivative in every tangent direction. -/
theorem endomorphismDerivative_inner_relation
    (Q : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y)
    (σ : ℝ) {x : M}
    (hQ : ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y (Q y)) x)
    (hmetric : ∀ᶠ y in 𝓝 x, ∀ a b : TangentSpace model y,
      inner ℝ (Q y a) b = σ * inner ℝ a (Q y b))
    (v a b : TangentSpace model x) :
    inner ℝ (endomorphismDerivative Q x v a) b =
      σ * inner ℝ a (endomorphismDerivative Q x v b) := by
  let A : ∀ y : M, TangentSpace model y := FiberBundle.extend Plane a
  let B : ∀ y : M, TangentSpace model y := FiberBundle.extend Plane b
  let V : ∀ y : M, TangentSpace model y := FiberBundle.extend Plane v
  have hA : ContMDiffAt model model.tangent ∞
      (fun y ↦ (A y : TangentBundle model M)) x :=
    FiberBundle.contMDiffAt_extend model Plane a
  have hB : ContMDiffAt model model.tangent ∞
      (fun y ↦ (B y : TangentBundle model M)) x :=
    FiberBundle.contMDiffAt_extend model Plane b
  have hQA := hQ.clm_bundle_apply hA
  have hQB := hQ.clm_bundle_apply hB
  have he : (fun y ↦ inner ℝ (Q y (A y)) (B y)) =ᶠ[𝓝 x]
      (fun y ↦ σ * inner ℝ (A y) (Q y (B y))) :=
    hmetric.mono (fun y hy ↦ hy (A y) (B y))
  have hd := congrArg (fun L : TangentSpace model x →L[ℝ] ℝ ↦ L (V x))
    (endomorphismMetric_scalar_mvfderiv_congr he)
  rw [mvfderiv_fun_mul mdifferentiableAt_const
    ((hA.inner_bundle hQB).mdifferentiableAt (by simp))] at hd
  simp only [mvfderiv_const, smul_zero, add_zero, smul_apply, smul_eq_mul] at hd
  have hm := CovariantDerivative.isMetricCompatible_leviCivitaConnection model (M := M)
  rw [hm.mvfderiv_inner_eq V (hQA.mdifferentiableAt (by simp))
      (hB.mdifferentiableAt (by simp)),
    hm.mvfderiv_inner_eq V (hA.mdifferentiableAt (by simp))
      (hQB.mdifferentiableAt (by simp))] at hd
  have hda := endomorphismDerivative_apply Q (hQ.mdifferentiableAt (by simp))
    A (hA.mdifferentiableAt (by simp)) (V x)
  have hdb := endomorphismDerivative_apply Q (hQ.mdifferentiableAt (by simp))
    B (hB.mdifferentiableAt (by simp)) (V x)
  have hra := hmetric.self_of_nhds (∇ A x (V x)) (B x)
  have hrb := hmetric.self_of_nhds (A x) (∇ B x (V x))
  have hresult : inner ℝ (endomorphismDerivative Q x (V x) (A x)) (B x) =
      σ * inner ℝ (A x) (endomorphismDerivative Q x (V x) (B x)) := by
    rw [hda, hdb, inner_sub_left, inner_sub_right]
    linear_combination hd - hra - hrb
  simpa only [A, B, V, FiberBundle.extend_apply_self] using hresult

end CriticalPoint
