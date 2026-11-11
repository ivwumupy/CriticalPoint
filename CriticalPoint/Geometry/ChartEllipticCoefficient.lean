module

public import CriticalPoint.Geometry.MetricChristoffel
public import CriticalPoint.Geometry.MetricDensity
public import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The actual chart divergence coefficient is uniformly elliptic

For the given smooth surface metric and a genuine native chart, define a
continuous linear operator on the original Euclidean model plane by the actual
Riemannian density times the existing inverse coordinate metric matrix. Its
coordinate evaluation is the usual densitized inverse-metric formula. It is
smooth, symmetric, and strictly positive on the true chart target. Every compact
subset of that target has a positive uniform coercivity constant and a finite
positive operator bound. No global compactness or Hausdorff assumption on the
surface, no isometric chart, and no supplied ellipticity premise is needed.

The existing cofactor expression and positive determinant give smoothness of
the inverse metric. The native matrix inverse theorem and positive definiteness
of the original coordinate metric give positivity and symmetry of its inverse;
the positive smooth density preserves both. The matrix-to-operator map is the
native Euclidean linear equivalence, preserving the original coordinate norm
and action. For compact bounds, the quadratic form is continuous and strictly
positive on the product with the Euclidean unit sphere. Its positive compact
minimum and degree-two homogeneity give coercivity, while compact boundedness
of the continuous operator norm gives the upper bound.

Source role: the standard geometric coefficient in the coordinate weak
Laplace equation, used for local elliptic regularity in the actual geometric
spectral realization underlying Gu–Yau, `critical-points.pdf`, Theorem 1.2.
The same coefficient is used in local surface coordinate constructions.
-/

@[expose] public section

open Bundle Set Matrix Metric
open scoped Manifold ContDiff Topology Matrix.Norms.Elementwise
noncomputable section
namespace CriticalPoint

private def matrixPlaneOperator : Matrix (Fin 2) (Fin 2) ℝ ≃L[ℝ] (Plane →L[ℝ] Plane) :=
  (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]

/-- The actual density times the native inverse coordinate metric operator. -/
def chartEllipticCoefficient (g : SmoothMetric M) (p : M) (z : Plane) : Plane →L[ℝ] Plane :=
  metricDensity g p z • LinearMap.toContinuousLinearMap
    (Matrix.toEuclideanLin (coordinateMetricInverse g p z))

/-- Coordinate evaluation in the original Euclidean model plane. -/
theorem chartEllipticCoefficient_apply (g : SmoothMetric M) (p : M) (z v : Plane) (i : Fin 2) :
    (chartEllipticCoefficient g p z v) i =
      metricDensity g p z * ∑ j : Fin 2, coordinateMetricInverse g p z i j * v j := by
  simp [chartEllipticCoefficient, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private theorem inverse_contDiffOn (g : SmoothMetric M) (p : M) :
    ContDiffOn ℝ ∞ (coordinateMetricInverse g p) (extChartAt model p).target := by
  let D : Plane → ℝ := fun z ↦ Matrix.det (fun i j : Fin 2 ↦ metricComponent g p i j z)
  have hD : ContDiffOn ℝ ∞ D (extChartAt model p).target := by
    have hDeq : D = fun z ↦ metricComponent g p 0 0 z * metricComponent g p 1 1 z -
        metricComponent g p 0 1 z * metricComponent g p 1 0 z := by
      funext z
      exact Matrix.det_fin_two _
    rw [hDeq]
    exact ((metricComponent_contDiffOn g p 0 0).mul (metricComponent_contDiffOn g p 1 1)).sub
      ((metricComponent_contDiffOn g p 0 1).mul (metricComponent_contDiffOn g p 1 0))
  have hDi := hD.inv (fun z hz ↦ (metricComponent_posDef g p hz).det_pos.ne')
  apply contDiffOn_pi.mpr
  intro i
  apply contDiffOn_pi.mpr
  intro j
  fin_cases i <;> fin_cases j
  · simpa [coordinateMetricInverse, D] using hDi.mul (metricComponent_contDiffOn g p 1 1)
  · simpa [coordinateMetricInverse, D] using hDi.mul (metricComponent_contDiffOn g p 0 1).neg
  · simpa [coordinateMetricInverse, D] using hDi.mul (metricComponent_contDiffOn g p 1 0).neg
  · simpa [coordinateMetricInverse, D] using hDi.mul (metricComponent_contDiffOn g p 0 0)

private theorem coefficient_smooth (g : SmoothMetric M) (p : M) :
    ContDiffOn ℝ ∞ (chartEllipticCoefficient g p) (extChartAt model p).target := by
  exact (metricDensity_pos_and_contDiffOn g p).2.smul
    (matrixPlaneOperator.contDiff.comp_contDiffOn (inverse_contDiffOn g p))

private theorem inverse_posDef (g : SmoothMetric M) (p : M) {z : Plane}
    (hz : z ∈ (extChartAt model p).target) : (coordinateMetricInverse g p z).PosDef := by
  rw [coordinateMetricInverse_eq_inv]
  exact (metricComponent_posDef g p hz).inv

private theorem coefficient_symmetric (g : SmoothMetric M) (p : M) {z : Plane}
    (hz : z ∈ (extChartAt model p).target) :
    (chartEllipticCoefficient g p z).toLinearMap.IsSymmetric := by
  have h := Matrix.isSymmetric_toEuclideanLin_iff.mpr (inverse_posDef g p hz).isHermitian
  intro v w
  change inner ℝ (metricDensity g p z • Matrix.toEuclideanLin (coordinateMetricInverse g p z) v) w =
    inner ℝ v (metricDensity g p z • Matrix.toEuclideanLin (coordinateMetricInverse g p z) w)
  rw [real_inner_smul_left, inner_smul_right, h v w]

private theorem coefficient_positive (g : SmoothMetric M) (p : M) {z v : Plane}
    (hz : z ∈ (extChartAt model p).target) (hv : v ≠ 0) :
    0 < inner ℝ (chartEllipticCoefficient g p z v) v := by
  have hvi : (fun i : Fin 2 ↦ v i) ≠ 0 := by
    intro h
    apply hv
    ext i
    exact congrFun h i
  have h := (inverse_posDef g p hz).dotProduct_mulVec_pos hvi
  have hi : inner ℝ (matrixPlaneOperator (coordinateMetricInverse g p z) v) v =
      (fun i : Fin 2 ↦ v i) ⬝ᵥ (coordinateMetricInverse g p z) *ᵥ (fun i ↦ v i) := by
    simp [matrixPlaneOperator, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      PiLp.inner_apply, RCLike.inner_apply, dotProduct, mul_comm]
  change 0 < inner ℝ (metricDensity g p z • matrixPlaneOperator (coordinateMetricInverse g p z) v) v
  rw [real_inner_smul_left, hi]
  exact mul_pos ((metricDensity_pos_and_contDiffOn g p).1 z hz) (by simpa using h)

private theorem coefficient_uniformBounds (g : SmoothMetric M) (p : M) (K : Set Plane)
    (hK : IsCompact K) (hU : K ⊆ (extChartAt model p).target) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ z ∈ K, ∀ v : Plane,
      c * ‖v‖ ^ 2 ≤ inner ℝ (chartEllipticCoefficient g p z v) v ∧
      ‖chartEllipticCoefficient g p z v‖ ≤ C * ‖v‖ := by
  have hA : ContinuousOn (chartEllipticCoefficient g p) K :=
    (coefficient_smooth g p).continuousOn.mono hU
  let Q : Plane × Plane → ℝ := fun x ↦ inner ℝ (chartEllipticCoefficient g p x.1 x.2) x.2
  have hS : IsCompact (K ×ˢ sphere (0 : Plane) 1) := hK.prod (isCompact_sphere _ _)
  have hQ : ContinuousOn Q (K ×ˢ sphere (0 : Plane) 1) := by
    have hAc : ContinuousOn (fun x : Plane × Plane ↦ chartEllipticCoefficient g p x.1)
        (K ×ˢ sphere (0 : Plane) 1) :=
      hA.comp continuous_fst.continuousOn (fun x hx ↦ hx.1)
    exact (hAc.clm_apply continuous_snd.continuousOn).inner continuous_snd.continuousOn
  have hQpos : ∀ x ∈ K ×ˢ sphere (0 : Plane) 1, 0 < Q x := by
    intro x hx
    have hn : ‖x.2‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hx.2
    exact coefficient_positive g p (hU hx.1) (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero))
  obtain ⟨c, hc, hclower⟩ := hS.exists_forall_le' hQ hQpos
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hA.norm
  let C : ℝ := max 1 B
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨c, C, hc, hC, ?_⟩
  intro z hz v
  have hAop : ‖chartEllipticCoefficient g p z‖ ≤ C := by
    have hAB : ‖chartEllipticCoefficient g p z‖ ≤ B := by
      simpa only [Real.norm_eq_abs, abs_norm] using hB z hz
    exact hAB.trans (le_max_right _ _)
  refine ⟨?_, (chartEllipticCoefficient g p z).le_opNorm v |>.trans
    (mul_le_mul_of_nonneg_right hAop (norm_nonneg _))⟩
  by_cases hv : v = 0
  · subst v
    simp
  let u : Plane := ‖v‖⁻¹ • v
  have hu : u ∈ sphere (0 : Plane) 1 := by
    rw [mem_sphere, dist_zero_right]
    simp only [u, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hrepr : ‖v‖ • u = v := by
    simp only [u, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]
  have hQrepr : inner ℝ (chartEllipticCoefficient g p z v) v =
      ‖v‖ ^ 2 * inner ℝ (chartEllipticCoefficient g p z u) u := by
    conv_lhs => rw [← hrepr]
    rw [map_smul, real_inner_smul_left, inner_smul_right]
    ring
  rw [hQrepr]
  exact (by simpa only [mul_comm] using
    mul_le_mul_of_nonneg_right (hclower (z, u) ⟨hz, hu⟩) (sq_nonneg ‖v‖))

/-- The actual density times inverse metric is smooth, symmetric and positive,
with uniform ellipticity and an operator bound on each true compact chart region. -/
theorem chartEllipticCoefficient_properties (g : SmoothMetric M) (p : M) :
    ContDiffOn ℝ ∞ (chartEllipticCoefficient g p) (extChartAt model p).target ∧
    (∀ z ∈ (extChartAt model p).target,
      (chartEllipticCoefficient g p z).toLinearMap.IsSymmetric ∧
      ∀ v : Plane, v ≠ 0 → 0 < inner ℝ (chartEllipticCoefficient g p z v) v) ∧
    (∀ K : Set Plane, IsCompact K → K ⊆ (extChartAt model p).target →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ z ∈ K, ∀ v : Plane,
        c * ‖v‖ ^ 2 ≤ inner ℝ (chartEllipticCoefficient g p z v) v ∧
        ‖chartEllipticCoefficient g p z v‖ ≤ C * ‖v‖) := by
  refine ⟨coefficient_smooth g p, ?_, coefficient_uniformBounds g p⟩
  intro z hz
  exact ⟨coefficient_symmetric g p hz, fun _ hv ↦ coefficient_positive g p hz hv⟩

end CriticalPoint
