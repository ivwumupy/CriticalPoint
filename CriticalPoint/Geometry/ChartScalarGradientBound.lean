module

public import CriticalPoint.Geometry.ChartScalarLocalizationDerivative
public import CriticalPoint.Geometry.MetricChartUniformBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Ring

/-!
# Uniform gradient control for scalar chart localization

Fix a smooth metric, a chart, and a compact subset of the true chart target.
A single positive constant bounds the Euclidean operator norm of the derivative
of every smooth scalar localization by the norm of that scalar's actual metric
gradient at the inverse-chart point. The constant is chosen before the scalar
function. No global compactness, separation, measure, support, or isometric-chart
hypothesis is used; the tangent norm and gradient belong to the original metric.

The genuine localization derivative is the manifold differential composed with
the inverse canonical tangent trivialization. The metric quadratic upper bound
on the compact chart set bounds this inverse trivialization by the square root
of one fixed constant. The same-metric Riesz identity and Cauchy–Schwarz then
bound each directional derivative, hence the operator norm. The canonical
trivialization need not be an isometry.

Source: metric localization in the surface Sobolev/Poincaré estimates used in
Gu–Yau, `critical-points.pdf`, §2.3 and §4. This is a localization estimate, not
itself a Sobolev inequality or a compactness theorem.
-/

public section

open Bundle Set
open scoped Manifold ContDiff Topology

noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

/-- One positive chart-dependent constant controls the localized derivative of
all smooth scalar functions by their gradient in the original metric. -/
theorem exists_chartScalarLocalization_gradient_bound
    (g : SmoothMetric M) (p : M) (K : Set Plane)
    (hK : IsCompact K) (hU : K ⊆ (extChartAt model p).target) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ B : ℝ, 0 < B ∧ ∀ (f : M → ℝ), ContMDiff model 𝓘(ℝ, ℝ) ∞ f →
      ∀ z ∈ K,
        ‖fderiv ℝ (chartScalarLocalization p f) z‖ ≤
          B * ‖gradient f ((extChartAt model p).symm z)‖ := by
  let _ : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨c, C, hc, hcC, hbound⟩ := exists_metricChart_uniformBounds g p K hK hU
  have hC : 0 < C := hc.trans_le hcC
  refine ⟨Real.sqrt C, Real.sqrt_pos.2 hC, ?_⟩
  intro f hf z hz
  have hd := (hasFDerivAt_chartScalarLocalization p f (hU hz)
    (hf.mdifferentiableAt (by simp))).fderiv
  refine (fderiv ℝ (chartScalarLocalization p f) z).opNorm_le_bound
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) ?_
  intro v
  rw [hd]
  let q : M := (extChartAt model p).symm z
  let L : Plane →L[ℝ] TangentSpace model q :=
    (trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ q
  have hquad : ‖L v‖ ^ 2 ≤ C * ‖v‖ ^ 2 := by
    have h := ((hbound z hz).2.2 v).2
    change inner ℝ (L v) (L v) ≤ C * ‖v‖ ^ 2 at h
    rwa [real_inner_self_eq_norm_sq] at h
  have hnorm : ‖L v‖ ≤ Real.sqrt C * ‖v‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    simpa only [mul_pow, Real.sq_sqrt hC.le] using hquad
  have hpair : mvfderiv model f q (L v) = inner ℝ (gradient f q) (L v) :=
    InnerProductSpace.toDual_symm_apply.symm
  change ‖mvfderiv model f q (L v)‖ ≤ (Real.sqrt C * ‖gradient f q‖) * ‖v‖
  rw [hpair]
  calc
    ‖inner ℝ (gradient f q) (L v)‖ ≤ ‖gradient f q‖ * ‖L v‖ := norm_inner_le_norm _ _
    _ ≤ ‖gradient f q‖ * (Real.sqrt C * ‖v‖) :=
      mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)
    _ = (Real.sqrt C * ‖gradient f q‖) * ‖v‖ := by ring

end CriticalPoint
