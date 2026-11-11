module

public import CriticalPoint.Geometry.EndomorphismCoordinates
public import CriticalPoint.Geometry.EndomorphismDivergence
import CriticalPoint.Geometry.ChartEnergyPairing
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# The actual endomorphism divergence in canonical coordinates

For any tangent endomorphism section differentiable at a true chart point,
its native Levi-Civita divergence has the literal coordinate formula obtained
by raising the derivative/output trace covector with the actual inverse metric.
The covariant coordinate jet is the true Frechet derivative plus the commutator
with the already proved Christoffel operator. No self-adjointness, global
smoothness, isometric chart or supplied coordinate identity is assumed.

The contraction order matters: the native divergence is the metric Riesz vector
of `v ↦ trace (X ↦ DU[X]v)`. For a general endomorphism it cannot be replaced by
the other slot contraction. Trace invariance under the genuine tangent
trivialization computes that covector; the actual Gram-to-covector identity and
its proved inverse then recover the vector coordinates. The section only needs
to be differentiable at the inverse-chart point, so the formula applies away
from the finite critical set of the weighted complementary projection.

Source role: Gu–Yau, `critical-points.pdf`, Propositions4.4–4.5 and5.1. This is the
pointwise geometric input for passing the actual divergence equations to local
weak limits and later identifying smooth native balances. It does not assert
any distributional extension, convergence, projection symmetry or limit balance.
-/

open Bundle Manifold Module Matrix
open scoped Manifold ContDiff Topology BigOperators
noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

private theorem trace_actual_coordinates (p : M) {x : M}
    (hx : x ∈ (extChartAt model p).source)
    (L : TangentSpace model x →L[ℝ] TangentSpace model x) :
    let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
    LinearMap.trace ℝ (TangentSpace model x) L.toLinearMap =
      ∑ i : Fin 2, (τ.continuousLinearMapAt ℝ x
        (L (τ.symmL ℝ x (EuclideanSpace.single i 1)))) i := by
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  have hτ : x ∈ τ.baseSet := by
    simpa only [τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hx
  let e := τ.continuousLinearEquivAt ℝ x hτ
  calc
    LinearMap.trace ℝ (TangentSpace model x) L.toLinearMap =
        LinearMap.trace ℝ Plane (e.toLinearEquiv.conj L.toLinearMap) :=
      (LinearMap.trace_conj' L.toLinearMap e.toLinearEquiv).symm
    _ = ∑ i : Fin 2, inner ℝ (EuclideanSpace.single i 1)
        (e (L (e.symm (EuclideanSpace.single i 1)))) := by
      simpa only [EuclideanSpace.basisFun_apply, LinearEquiv.conj_apply_apply,
        ContinuousLinearEquiv.coe_toLinearEquiv, ContinuousLinearMap.coe_coe,
        ContinuousLinearEquiv.coe_symm_toLinearEquiv] using
        LinearMap.trace_eq_sum_inner (e.toLinearEquiv.conj L.toLinearMap)
          (EuclideanSpace.basisFun (Fin 2) ℝ)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [EuclideanSpace.inner_single_left]
      simp only [map_one, one_mul]
      rw [show (e : TangentSpace model x → Plane) = τ.continuousLinearMapAt ℝ x from
        τ.coe_continuousLinearEquivAt_eq hτ]
      rw [show (e.symm : Plane → TangentSpace model x) = τ.symmL ℝ x from
        τ.symm_continuousLinearEquivAt_eq hτ]

/-- Raise the actual derivative/output trace covector, including the true LC correction. -/
@[expose] public def canonicalEndomorphismDivergence (g : SmoothMetric M) (p : M) (z : Plane)
    (C : Plane →L[ℝ] Plane) (H : Plane →L[ℝ] Plane →L[ℝ] Plane) : Plane :=
  ∑ k : Fin 2, (∑ l : Fin 2, coordinateMetricInverse g p z k l *
    (∑ i : Fin 2,
      (H (EuclideanSpace.single i 1) (EuclideanSpace.single l 1) +
        endomorphismConnectionCoordinate g p z (EuclideanSpace.single i 1)
          (C (EuclideanSpace.single l 1)) -
        C (endomorphismConnectionCoordinate g p z (EuclideanSpace.single i 1)
          (EuclideanSpace.single l 1))) i)) • EuclideanSpace.single k 1

/-- The literal native divergence formula at a true chart point, requiring only local differentiability. -/
public theorem endomorphismDivergence_coordinate_formula (g : SmoothMetric M) (p : M)
    (U : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y) {z : Plane}
    (hz : z ∈ (extChartAt model p).target)
    (hU : MDifferentiableAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane))
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun q : M ↦ TangentSpace model q →L[ℝ] TangentSpace model q) y (U y))
      ((extChartAt model p).symm z)) :
    let _g : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
    let x := (extChartAt model p).symm z
    τ.continuousLinearMapAt ℝ x (endomorphismDivergence U x) =
      canonicalEndomorphismDivergence g p z (endomorphismCoordinate p U z)
        (fderiv ℝ (endomorphismCoordinate p U) z) := by
  let _g : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  let x := (extChartAt model p).symm z
  have hx : x ∈ (extChartAt model p).source := (extChartAt model p).map_target hz
  let C := endomorphismCoordinate p U z
  let H := fderiv ℝ (endomorphismCoordinate p U) z
  let Γ := endomorphismConnectionCoordinate g p z
  let d (l : Fin 2) : ℝ := ∑ i : Fin 2,
    (H (EuclideanSpace.single i 1) (EuclideanSpace.single l 1) +
      Γ (EuclideanSpace.single i 1) (C (EuclideanSpace.single l 1)) -
      C (Γ (EuclideanSpace.single i 1) (EuclideanSpace.single l 1))) i
  have hcov (l : Fin 2) : inner ℝ (endomorphismDivergence U x)
      (coordinateFrame p l x) = d l := by
    rw [inner_endomorphismDivergence]
    rw [trace_actual_coordinates p hx]
    apply Finset.sum_congr rfl
    intro i _
    have h := congrArg (fun A : Plane →L[ℝ] Plane ↦
      A (EuclideanSpace.single l 1))
      (fderiv_endomorphismCoordinate g p U hz hU (EuclideanSpace.single i 1))
    change H (EuclideanSpace.single i 1) (EuclideanSpace.single l 1) =
      τ.continuousLinearMapAt ℝ x
        (endomorphismDerivative U x (τ.symmL ℝ x (EuclideanSpace.single i 1))
          (coordinateFrame p l x)) -
        Γ (EuclideanSpace.single i 1) (C (EuclideanSpace.single l 1)) +
        C (Γ (EuclideanSpace.single i 1) (EuclideanSpace.single l 1)) at h
    have hi := congrArg (fun v : Plane ↦ v i) h
    change (H (EuclideanSpace.single i 1) (EuclideanSpace.single l 1)) i =
      (τ.continuousLinearMapAt ℝ x
        (endomorphismDerivative U x (τ.symmL ℝ x (EuclideanSpace.single i 1))
          (coordinateFrame p l x))) i -
        (Γ (EuclideanSpace.single i 1) (C (EuclideanSpace.single l 1))) i +
        (C (Γ (EuclideanSpace.single i 1) (EuclideanSpace.single l 1))) i at hi
    change (τ.continuousLinearMapAt ℝ x
        (endomorphismDerivative U x (τ.symmL ℝ x (EuclideanSpace.single i 1))
          (coordinateFrame p l x))) i = _
    change _ = (H (EuclideanSpace.single i 1) (EuclideanSpace.single l 1)) i +
      (Γ (EuclideanSpace.single i 1) (C (EuclideanSpace.single l 1))) i -
      (C (Γ (EuclideanSpace.single i 1) (EuclideanSpace.single l 1))) i
    linarith
  have hraise : coordinateMetricInverse g p z *ᵥ d =
      fun i ↦ (τ.continuousLinearMapAt ℝ x (endomorphismDivergence U x)) i := by
    have hd : d = fun l ↦ inner ℝ (endomorphismDivergence U x) (coordinateFrame p l x) :=
      funext fun l ↦ (hcov l).symm
    rw [hd, ← chartEnergy_metric_mulVec g p hz (endomorphismDivergence U x),
      Matrix.mulVec_mulVec, coordinateMetricInverse_mul_metric g p hz, Matrix.one_mulVec]
    rfl
  dsimp only
  change τ.continuousLinearMapAt ℝ x (endomorphismDivergence U x) = _
  rw [canonicalEndomorphismDivergence]
  have hrepr := (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr
    (τ.continuousLinearMapAt ℝ x (endomorphismDivergence U x))
  simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, ← hraise,
    Matrix.mulVec, dotProduct, d, H, C, Γ] using hrepr.symm

end CriticalPoint
