module

public import CriticalPoint.Geometry.KillingFromCoordinateProjection
public import CriticalPoint.Geometry.WeightedAuxiliaryTensorEstimates
import CriticalPoint.Geometry.ChartEnergyPairing
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-!
# Cancellation of the actual weighted projection limit balance

At a true canonical chart point for a smooth surface metric, let C belong to
that metric's projection fiber, let v be real, and let G be the Euclidean
representative of the scalar differential. Put f = 1/(1+v²), A = f(C-id/2),
and Z = canonicalMetricGradient(toDual G). For any operator-valued jet K of A,
form the product-rule jet H(a) = (1+v²)K(a) + (2v inner G a)A.
The principal theorem proves that the weighted balance
`div(A,K) = (f'-f) C Z - (f'/2) Z` implies `div(C,H) = -C Z`.
Both divergences use the production Levi-Civita Christoffel operators and
inverse metric. Fiber self-adjointness is for the original pulled-back metric.

The actual coordinate Gram identity and its inverse first identify metric
raising by its pairing with the inverse tangent frame. Self-adjointness then
gives `raise(D composed with C) = C(raise D)`. Expanding the actual divergence
shows that the constant identity has zero Christoffel commutator and that the
scalar jet contributes precisely this raised covector. Finally,
`(1+v²)f = 1` and `(1+v²)f' = -2vf` cancel the two vector coefficients.
No Euclidean symmetry or isometric-chart condition is used.

Source: Gu–Yau, `critical-points.pdf`, Proposition 4.4, p.14, final weighted
product-rule cancellation. This is the pointwise algebra needed after the
analytic weak-limit passage and the weak derivative product rule have been
proved. It does not construct the limiting fields, their integrability, or
their distributional test identities; those are inputs of the separate
original-projection-balances assembly.
-/

open Bundle Manifold Module Matrix
open scoped Manifold ContDiff Topology BigOperators
noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

private theorem metricGradient_component (g : SmoothMetric M) (p : M) (z : Plane)
    (D : Plane →L[ℝ] ℝ) (i : Fin 2) :
    canonicalMetricGradient g p z D i =
      ∑ j : Fin 2, coordinateMetricInverse g p z i j * D (EuclideanSpace.single j 1) := by
  fin_cases i <;> simp [canonicalMetricGradient, PiLp.smul_apply]

private theorem metricGradient_pairing (g : SmoothMetric M) (p : M) {z : Plane}
    (hz : z ∈ (extChartAt model p).target) (D : Plane →L[ℝ] ℝ) (a : Plane) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    let L := (trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ
      ((extChartAt model p).symm z)
    inner ℝ (L (canonicalMetricGradient g p z D)) (L a) = D a := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  let x := (extChartAt model p).symm z
  let L := τ.symmL ℝ x
  let Z := canonicalMetricGradient g p z D
  have hx : x ∈ τ.baseSet := by
    simpa only [x, τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt model p).map_target hz
  have hforward (b : Plane) : τ.linearMapAt ℝ x (L b) = b :=
    τ.continuousLinearMapAt_symmL hx b
  have hmetric := chartEnergy_metric_mulVec g p hz (L Z)
  dsimp only at hmetric
  change Matrix.of (fun i j : Fin 2 ↦ metricComponent g p i j z) *ᵥ
    (fun k ↦ (τ.linearMapAt ℝ x (L Z)) k) =
      (fun l ↦ inner ℝ (L Z) (coordinateFrame p l x)) at hmetric
  rw [hforward] at hmetric
  have hcoord : (fun k ↦ Z k) = coordinateMetricInverse g p z *ᵥ
      (fun j ↦ D (EuclideanSpace.single j 1)) := by
    funext k
    exact metricGradient_component g p z D k
  rw [hcoord, Matrix.mulVec_mulVec, metric_mul_coordinateMetricInverse g p hz,
    Matrix.one_mulVec] at hmetric
  have hb (j : Fin 2) : inner ℝ (L Z) (L (EuclideanSpace.single j 1)) =
      D (EuclideanSpace.single j 1) := (congrFun hmetric j).symm
  change inner ℝ (L Z) (L a) = D a
  have ha : a = ∑ j : Fin 2, a j • EuclideanSpace.single j 1 := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr a).symm
  rw [ha]
  simp only [map_sum, map_smul, inner_sum, real_inner_smul_right, hb, smul_eq_mul]

private theorem metricGradient_comp_projection (g : SmoothMetric M) (p : M) {z : Plane}
    (hz : z ∈ (extChartAt model p).target) (C : Plane →L[ℝ] Plane)
    (hC : C ∈ chartProjectionFiber g p z) (D : Plane →L[ℝ] ℝ) :
    canonicalMetricGradient g p z (D.comp C) = C (canonicalMetricGradient g p z D) := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  let x := (extChartAt model p).symm z
  let L := τ.symmL ℝ x
  let Z := canonicalMetricGradient g p z D
  have hx : x ∈ τ.baseSet := by
    simpa only [x, τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt model p).map_target hz
  have hself : ∀ a b, inner ℝ (L (C a)) (L b) = inner ℝ (L a) (L (C b)) := hC.2.2
  have hpair : ∀ b, inner ℝ (L (canonicalMetricGradient g p z (D.comp C))) (L b) =
      inner ℝ (L (C Z)) (L b) := by
    intro b
    rw [hself]
    exact (metricGradient_pairing g p hz (D.comp C) b).trans
      (metricGradient_pairing g p hz D (C b)).symm
  have hEq : L (canonicalMetricGradient g p z (D.comp C)) = L (C Z) := by
    apply ext_inner_right ℝ
    intro b
    have h := hpair (τ.continuousLinearMapAt ℝ x b)
    rwa [τ.symmL_continuousLinearMapAt hx] at h
  have h := congrArg (τ.continuousLinearMapAt ℝ x) hEq
  simpa only [L, τ.continuousLinearMapAt_symmL hx] using h

private theorem covector_apply_sum (D : Plane →L[ℝ] ℝ) (b : Plane) :
    D b = ∑ i : Fin 2, D (EuclideanSpace.single i 1) * b i := by
  have h := congrArg D ((EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr b)
  simpa only [map_sum, map_smul, EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply, smul_eq_mul, mul_comm] using h.symm

private theorem canonical_divergence_rescale (g : SmoothMetric M) (p : M) (z : Plane)
    (r s : ℝ) (C : Plane →L[ℝ] Plane) (K : Plane →L[ℝ] Plane →L[ℝ] Plane)
    (D : Plane →L[ℝ] ℝ) :
    canonicalEndomorphismDivergence g p z (r • C + s • ContinuousLinearMap.id ℝ Plane)
      (r • K + D.smulRight C) =
      r • canonicalEndomorphismDivergence g p z C K +
        canonicalMetricGradient g p z (D.comp C) := by
  have hD0 := covector_apply_sum D (C (EuclideanSpace.single 0 1))
  have hD1 := covector_apply_sum D (C (EuclideanSpace.single 1 1))
  simp only [Fin.sum_univ_two] at hD0 hD1
  ext k
  fin_cases k <;>
    simp [canonicalEndomorphismDivergence, canonicalMetricGradient,
      ContinuousLinearMap.smulRight_apply, map_add, map_smul, PiLp.smul_apply,
      hD0, hD1] <;> ring

private theorem metricGradient_smul_sub (g : SmoothMetric M) (p : M) (z : Plane)
    (r s : ℝ) (D E : Plane →L[ℝ] ℝ) :
    canonicalMetricGradient g p z (r • (D - s • E)) =
      r • (canonicalMetricGradient g p z D - s • canonicalMetricGradient g p z E) := by
  ext k
  fin_cases k <;> simp [canonicalMetricGradient, PiLp.smul_apply] <;> ring

private theorem auxiliaryTensorWeight_deriv (v : ℝ) :
    deriv auxiliaryTensorWeight v = -(2 * v) / (1 + v ^ 2) ^ 2 := by
  have h := ((hasDerivAt_id v).pow 2).const_add 1
  change deriv (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) v = _
  simpa [one_div, Pi.inv_def] using
    (h.inv (by positivity : (1 : ℝ) + v ^ 2 ≠ 0)).deriv

/-- Pointwise cancellation of the actual weighted projection divergence balance. -/
public theorem canonical_projection_balance_of_weighted_balance
    (g : SmoothMetric M) (p : M) {z : Plane}
    (hz : z ∈ (extChartAt model p).target) (v : ℝ) (G : Plane)
    (C : Plane →L[ℝ] Plane) (hC : C ∈ chartProjectionFiber g p z)
    (K : Plane →L[ℝ] Plane →L[ℝ] Plane) :
    let f := auxiliaryTensorWeight v
    let A := f • (C - (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ Plane)
    let Z := canonicalMetricGradient g p z (InnerProductSpace.toDual ℝ Plane G)
    let H := (1 + v ^ 2) • K +
      ((2 * v) • InnerProductSpace.toDual ℝ Plane G).smulRight A
    canonicalEndomorphismDivergence g p z A K =
      (deriv auxiliaryTensorWeight v - f) • C Z -
        (deriv auxiliaryTensorWeight v / 2) • Z →
      canonicalEndomorphismDivergence g p z C H = -(C Z) := by
  let f := auxiliaryTensorWeight v
  let A := f • (C - (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ Plane)
  let D := InnerProductSpace.toDual ℝ Plane G
  let Z := canonicalMetricGradient g p z D
  let H := (1 + v ^ 2) • K + ((2 * v) • D).smulRight A
  change canonicalEndomorphismDivergence g p z A K =
    (deriv auxiliaryTensorWeight v - f) • C Z -
      (deriv auxiliaryTensorWeight v / 2) • Z →
    canonicalEndomorphismDivergence g p z C H = -(C Z)
  intro hbalance
  have hv : (1 : ℝ) + v ^ 2 ≠ 0 := by positivity
  have hinv : (1 + v ^ 2) * f = 1 := by
    exact mul_inv_cancel₀ hv
  have hCeq : C = (1 + v ^ 2) • A + (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ Plane := by
    simp only [A, smul_smul, hinv, one_smul, sub_add_cancel]
  have hcomp : ((2 * v) • D).comp A = (2 * v * f) •
      (D.comp C - (1 / 2 : ℝ) • D) := by
    ext b
    simp [A]
    ring
  have hproduct : canonicalEndomorphismDivergence g p z C H =
      (1 + v ^ 2) • canonicalEndomorphismDivergence g p z A K +
        (2 * v * f) • (C Z - (1 / 2 : ℝ) • Z) := by
    calc
      _ = canonicalEndomorphismDivergence g p z
          ((1 + v ^ 2) • A + (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ Plane) H := by
        rw [← hCeq]
      _ = _ := by
        rw [canonical_divergence_rescale, hcomp, metricGradient_smul_sub,
          metricGradient_comp_projection g p hz C hC]
  have hderiv : (1 + v ^ 2) * deriv auxiliaryTensorWeight v = -(2 * v * f) := by
    rw [auxiliaryTensorWeight_deriv]
    dsimp only [f, auxiliaryTensorWeight]
    field_simp
  rw [hproduct, hbalance]
  have hcoef : (1 + v ^ 2) * (deriv auxiliaryTensorWeight v - f) + 2 * v * f = -1 := by
    nlinarith [hderiv, hinv]
  have hzero : -(1 + v ^ 2) * (deriv auxiliaryTensorWeight v / 2) -
      (2 * v * f) * (1 / 2) = 0 := by
    nlinarith [hderiv]
  calc
    _ = ((1 + v ^ 2) * (deriv auxiliaryTensorWeight v - f) + 2 * v * f) • C Z +
        (-(1 + v ^ 2) * (deriv auxiliaryTensorWeight v / 2) - (2 * v * f) * (1 / 2)) • Z := by
      module
    _ = _ := by rw [hcoef, hzero]; simp

end CriticalPoint
