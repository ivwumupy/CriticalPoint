module

public import CriticalPoint.Geometry.EndomorphismDivergence
public import CriticalPoint.Geometry.EndomorphismTrace
public import CriticalPoint.Geometry.HessianCurvature
public import CriticalPoint.Geometry.GaussianCurvature
import Mathlib.Tactic.Ring

/-!
# Divergence of the actual Hessian

`endomorphismDivergence_hessian` proves
`div (hessian u) = gradient (laplacian u) + gaussianCurvature • gradient u`
for globally C∞ `u` in the given smooth Riemannian surface. All operations,
including the metric dual and standard-sign Gaussian curvature, are the
existing actual ones; no alternative metric or volume is introduced.

The divergence contracts the differentiation direction with the output:
its pairing with `w` is the trace of `v ↦ D_Hess(v)w`. Evaluate the actual
Hessian commutator on genuine C∞ center extensions and use the proved tensor
evaluation and Gauss formula. Subtracting `D_Hess(w)` leaves
`v ↦ K • (inner w (grad u) • v - inner v (grad u) • w)`.
The trace of the identity is two and that of the rank-one map is
`inner (grad u) w`, so this curvature term has trace `+K * inner (grad u) w`.

Actual Hom smoothness of the Hessian supplies differentiability for the
proved trace-derivative identity. Metric-Riesz duality then identifies the
remaining differential with `gradient (laplacian u)`. No differentiated
Hessian symmetry, regularity of `K`, assumed global frame, or supplied
Bochner/Ricci identity is needed. The extension fields are used only with
proved C∞ regularity at their common center.

Source: the standard-sign surface Hessian-divergence identity underlying
Gu–Yau, `critical-points.pdf`, §2 and its Bochner calculus.
-/

@[expose] public section

open Bundle FiberBundle ContinuousLinearMap
open scoped Manifold ContDiff

noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

private lemma hessianDivergence_comm
    (u : M → ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (x : M)
    (v w : TangentSpace model x) :
    endomorphismDerivative (hessian u) x v w - endomorphismDerivative (hessian u) x w v =
      gaussianCurvature x •
        (inner ℝ w (gradient u x) • v - inner ℝ v (gradient u x) • w) := by
  have hv := FiberBundle.contMDiffAt_extend (k := ∞) model Plane v
  have hw := FiberBundle.contMDiffAt_extend (k := ∞) model Plane w
  have hc := hessianDerivative_comm u hu (FiberBundle.extend Plane v)
    (FiberBundle.extend Plane w) hv hw
  have ht := curvatureTensor_apply (FiberBundle.extend Plane v)
    (FiberBundle.extend Plane w) (gradient u) hv hw (gradient_contMDiff u hu x)
  simp only [FiberBundle.extend_apply_self] at hc ht
  rw [← ht, curvatureTensor_eq_gauss_form] at hc
  exact hc

private lemma hessianDivergence_trace_gauss (x : M) (g w : TangentSpace model x) :
    LinearMap.trace ℝ (TangentSpace model x)
      (gaussianCurvature x •
        (inner ℝ w g • (LinearMap.id : TangentSpace model x →ₗ[ℝ] TangentSpace model x) -
          (innerSL ℝ g).toLinearMap.smulRight w)) =
      gaussianCurvature x * inner ℝ g w := by
  have hdim : Module.finrank ℝ (TangentSpace model x) = 2 := by
    change Module.finrank ℝ Plane = 2
    simp [Plane]
  rw [map_smul, map_sub, map_smul, LinearMap.trace_id, LinearMap.trace_smulRight, hdim]
  simp only [Nat.cast_ofNat, smul_eq_mul, coe_coe, innerSL_apply_apply]
  rw [real_inner_comm w g]
  ring

/-- The actual Hessian divergence is the Laplacian gradient plus the positive
Gaussian-curvature term, for a globally smooth scalar function. -/
theorem endomorphismDivergence_hessian
    (u : M → ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (x : M) :
    endomorphismDivergence (hessian u) x =
      gradient (laplacian u) x + gaussianCurvature x • gradient u x := by
  apply ext_inner_right ℝ
  intro w
  have hmaps :
      ((endomorphismDerivative (hessian u) x).flip w).toLinearMap -
          (endomorphismDerivative (hessian u) x w).toLinearMap =
        gaussianCurvature x •
          (inner ℝ w (gradient u x) •
              (LinearMap.id : TangentSpace model x →ₗ[ℝ] TangentSpace model x) -
            (innerSL ℝ (gradient u x)).toLinearMap.smulRight w) := by
    ext v
    simpa only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      LinearMap.smulRight_apply, coe_coe, flip_apply, innerSL_apply_apply,
      real_inner_comm (gradient u x) v] using hessianDivergence_comm u hu x v w
  have htr := congrArg (LinearMap.trace ℝ (TangentSpace model x)) hmaps
  rw [map_sub, hessianDivergence_trace_gauss] at htr
  have hH := (hessian_contMDiff u hu x).mdifferentiableAt (by simp)
  have hgrad : inner ℝ (gradient (laplacian u) x) w = mvfderiv model (laplacian u) x w :=
    InnerProductSpace.toDual_symm_apply
  rw [inner_endomorphismDivergence, inner_add_left, real_inner_smul_left, hgrad]
  rw [trace_endomorphismDerivative (hessian u) hH w] at htr
  change _ - mvfderiv model (laplacian u) x w = _ at htr
  exact sub_eq_iff_eq_add.mp htr |>.trans (add_comm _ _)

end CriticalPoint
