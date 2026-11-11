module

public import CriticalPoint.Geometry.MetricTopology
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Coordinate-metric transformation on genuine chart overlaps

For an actual smooth metric `g`, its existing `metricComponent` matrices satisfy
`Gp(x) = J.transpose * Gq(ψ x) * J`. The transition `ψ` is the extended chart at
`q` composed with the inverse extended chart at `p`, and `J` is the actual
Fréchet derivative of this transition in the Euclidean coordinate basis. The
point `x` must lie in the first chart target and its inverse image in the
second chart source. No identity outside this genuine overlap is asserted.
Compactness and orientation are not needed.

The full-plane model makes inverse charts differentiable at target points.
Continuity pulls the open second chart source back to a neighborhood of `x`,
where `inverseChartq ∘ ψ = inverseChartp`. Differentiate this neighborhood
identity and apply the manifold chain rule. The vector-space derivative formula
retains both canonical `NormedSpace.fromTangentSpace` identifications. The
resulting tangent-space cast is removed only after proving that the basepoints
are equal by the second chart's inverse law. Finally pull back `g.inner` itself
as a bilinear form and use the standard matrix formula for a bilinear pullback.
No metric instance or coordinate matrix is substituted.

Source: standard coordinate Riemannian geometry, supplying the transition
prerequisite for geometric chart densities and Riemannian volume underlying
Gu–Yau's geometric integrals. This module proves neither a density gluing result
nor a volume construction or spectral conclusion.
-/

public section

open Bundle Set
open scoped Manifold ContDiff Topology Matrix

noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

private lemma inverseChart_mdifferentiableAt (p : M) {x : Plane}
    (hx : x ∈ (extChartAt model p).target) :
    MDifferentiableAt model model (extChartAt model p).symm x := by
  simpa [model, mdifferentiableWithinAt_univ] using
    (mdifferentiableWithinAt_extChartAt_symm (I := model) hx)

private lemma inverseChart_transition_eventuallyEq (p q : M) {x : Plane}
    (hx : x ∈ (extChartAt model p).target)
    (hq : (extChartAt model p).symm x ∈ (extChartAt model q).source) :
    (extChartAt model q).symm ∘ ((extChartAt model q) ∘ (extChartAt model p).symm)
      =ᶠ[𝓝 x] (extChartAt model p).symm := by
  have hqN : (extChartAt model q).source ∈ 𝓝 ((extChartAt model p).symm x) :=
    (isOpen_extChartAt_source (I := model) q).mem_nhds hq
  filter_upwards [(inverseChart_mdifferentiableAt p hx).continuousAt.preimage_mem_nhds hqN]
    with y hy
  exact (extChartAt model q).left_inv hy

private lemma inverseChart_transition_mfderiv (p q : M) {x : Plane}
    (hx : x ∈ (extChartAt model p).target)
    (hq : (extChartAt model p).symm x ∈ (extChartAt model q).source)
    (v : Plane) :
    let ψ : Plane → Plane := (extChartAt model q) ∘ (extChartAt model p).symm
    (mfderiv model model (extChartAt model q).symm (ψ x))
      ((NormedSpace.fromTangentSpace (ψ x)).symm ((fderiv ℝ ψ x) v)) =
    (tangentSpaceCast model ((extChartAt model p).symm x)
      ((extChartAt model q).symm (ψ x)))
      ((mfderiv model model (extChartAt model p).symm x)
        ((NormedSpace.fromTangentSpace x).symm v)) := by
  dsimp only
  let ψ : Plane → Plane := (extChartAt model q) ∘ (extChartAt model p).symm
  have hp := inverseChart_mdifferentiableAt p hx
  have hq' : MDifferentiableAt model model (extChartAt model q)
      ((extChartAt model p).symm x) :=
    mdifferentiableAt_extChartAt (by simpa only [extChartAt_source] using hq)
  have hψ : MDifferentiableAt model model ψ x := hq'.comp x hp
  have hqi := inverseChart_mdifferentiableAt q ((extChartAt model q).map_source hq)
  have hd := (inverseChart_transition_eventuallyEq p q hx hq).mfderiv_eq
    (I := model) (I' := model)
  rw [mfderiv_comp x hqi hψ, mfderiv_eq_fderiv] at hd
  have h := congrArg (fun L ↦ L ((NormedSpace.fromTangentSpace x).symm v)) hd
  simpa only [ψ, Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] using h

/-- The literal component matrix transforms by the actual chart-transition
Jacobian on the overlap, in the Euclidean coordinate basis. -/
theorem metricComponent_transition (g : SmoothMetric M) (p q : M) {x : Plane}
    (hx : x ∈ (extChartAt model p).target)
    (hq : (extChartAt model p).symm x ∈ (extChartAt model q).source) :
    let ψ : Plane → Plane := (extChartAt model q) ∘ (extChartAt model p).symm
    let J : Matrix (Fin 2) (Fin 2) ℝ := LinearMap.toMatrix
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (fderiv ℝ ψ x).toLinearMap
    Matrix.of (fun i j : Fin 2 ↦ metricComponent g p i j x) =
      J.transpose * Matrix.of (fun i j : Fin 2 ↦ metricComponent g q i j (ψ x)) * J := by
  let ψ : Plane → Plane := (extChartAt model q) ∘ (extChartAt model p).symm
  let D : Plane →ₗ[ℝ] Plane := (fderiv ℝ ψ x).toLinearMap
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let Lp : Plane →ₗ[ℝ] TangentSpace model ((extChartAt model p).symm x) :=
    (mfderiv model model (extChartAt model p).symm x).toLinearMap.comp
      (NormedSpace.fromTangentSpace x).symm.toLinearMap
  let Lq : Plane →ₗ[ℝ] TangentSpace model ((extChartAt model q).symm (ψ x)) :=
    (mfderiv model model (extChartAt model q).symm (ψ x)).toLinearMap.comp
      (NormedSpace.fromTangentSpace (ψ x)).symm.toLinearMap
  let Bp : LinearMap.BilinForm ℝ Plane :=
    (g.inner ((extChartAt model p).symm x)).toBilinForm.comp Lp Lp
  let Bq : LinearMap.BilinForm ℝ Plane :=
    (g.inner ((extChartAt model q).symm (ψ x))).toBilinForm.comp Lq Lq
  have hbase : (extChartAt model q).symm (ψ x) = (extChartAt model p).symm x :=
    (extChartAt model q).left_inv hq
  have hB : Bp = Bq.comp D D := by
    ext v w
    change g.inner ((extChartAt model p).symm x) (Lp v) (Lp w) =
      g.inner ((extChartAt model q).symm (ψ x)) (Lq (D v)) (Lq (D w))
    have hv : Lq (D v) = tangentSpaceCast model ((extChartAt model p).symm x)
        ((extChartAt model q).symm (ψ x)) (Lp v) :=
      inverseChart_transition_mfderiv p q hx hq v
    have hw : Lq (D w) = tangentSpaceCast model ((extChartAt model p).symm x)
        ((extChartAt model q).symm (ψ x)) (Lp w) :=
      inverseChart_transition_mfderiv p q hx hq w
    rw [hv, hw, hbase]
    rfl
  have hp : LinearMap.BilinForm.toMatrix b Bp =
      fun i j : Fin 2 ↦ metricComponent g p i j x := by
    ext i j
    simp only [LinearMap.BilinForm.toMatrix_apply, b, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply]
    rfl
  have hq' : LinearMap.BilinForm.toMatrix b Bq =
      fun i j : Fin 2 ↦ metricComponent g q i j (ψ x) := by
    ext i j
    simp only [LinearMap.BilinForm.toMatrix_apply, b, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply]
    rfl
  change Matrix.of (fun i j : Fin 2 ↦ metricComponent g p i j x) =
    (LinearMap.toMatrix b b D).transpose *
      Matrix.of (fun i j : Fin 2 ↦ metricComponent g q i j (ψ x)) * LinearMap.toMatrix b b D
  rw [← hp, ← hq', hB]
  exact LinearMap.BilinForm.toMatrix_comp b b Bq D D

end CriticalPoint
