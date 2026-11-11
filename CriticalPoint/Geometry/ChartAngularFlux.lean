module

public import CriticalPoint.Geometry.GradientAngularFlux
public import CriticalPoint.Algebra.OrthonormalAreaTransfer
public import CriticalPoint.Geometry.ChartVectorField
import CriticalPoint.Geometry.MetricChristoffel

/-!
# Chart density and angular-flux pairing

The actual inverse tangent chart is a continuous linear equivalence on the
true chart target. Its Gram matrix is the metric component matrix, so the
Riemannian density is the absolute determinant in any ordered orthonormal
frame. The densitized coordinate flux pairing is therefore minus the signed
metric pairing against the transported, rotated circle tangent.

This pointwise identity supplies the metric and orientation factor for the
angular-residue calculation. It makes no circle-limit assertion.
-/

@[expose] public section

open Bundle Filter Set InnerProductSpace ContinuousLinearMap TopologicalSpace
open scoped Manifold ContDiff Topology BigOperators
noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

private lemma angular_coordinateFrame_eq_inverseChart (p : M) (v : Plane) {z : Plane}
    (hz : z ∈ (extChartAt model p).target) :
    (trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ
        ((extChartAt model p).symm z) v =
      mfderiv model model (extChartAt model p).symm z
        ((NormedSpace.fromTangentSpace z).symm v) := by
  have hx : (extChartAt model p).symm z ∈ (chartAt Plane p).source := by
    simpa only [extChartAt_source] using (extChartAt model p).map_target hz
  have h := congrArg
    (fun L : Plane →L[ℝ] TangentSpace model ((extChartAt model p).symm z) ↦ L v)
    (TangentBundle.symmL_trivializationAt (I := model) hx)
  change (trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ
      ((extChartAt model p).symm z) v =
    mfderivWithin model model (extChartAt model p).symm (Set.range model)
      (extChartAt model p ((extChartAt model p).symm z))
      ((NormedSpace.fromTangentSpace (extChartAt model p ((extChartAt model p).symm z))).symm v)
    at h
  rw [(extChartAt model p).right_inv hz] at h
  simpa [model] using h

/-- The true inverse tangent chart on the canonical chart target. -/
def chartTangentEquiv (p : M) (z : Plane) (hz : z ∈ (extChartAt model p).target) :
    Plane ≃L[ℝ] TangentSpace model ((extChartAt model p).symm z) :=
  ((trivializationAt Plane (TangentSpace model : M → Type _) p).continuousLinearEquivAt ℝ
    ((extChartAt model p).symm z) (by
      simpa only [TangentBundle.trivializationAt_baseSet,extChartAt_source] using
        (extChartAt model p).map_target hz)).symm

/-- The inverse tangent chart agrees with the inverse bundle trivialization. -/
theorem chartTangentEquiv_apply (p : M) (z : Plane)
    (hz : z ∈ (extChartAt model p).target) (v : Plane) :
    chartTangentEquiv p z hz v =
      (trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ
        ((extChartAt model p).symm z) v := by
  exact congrFun (Trivialization.symm_continuousLinearEquivAt_eq _ _) v

/-- The actual chart metric components are the Gram matrix of its tangent map. -/
theorem metricComponent_eq_chartTangentEquiv_inner (g : SmoothMetric M) (p : M)
    (z : Plane) (hz : z ∈ (extChartAt model p).target) (i j : Fin 2) :
    letI _angularChartMetric : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    metricComponent g p i j z = inner ℝ
      (chartTangentEquiv p z hz (EuclideanSpace.single i 1))
      (chartTangentEquiv p z hz (EuclideanSpace.single j 1)) := by
  let _angularChartMetric : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  rw [chartTangentEquiv_apply,chartTangentEquiv_apply,
    angular_coordinateFrame_eq_inverseChart p _ hz,angular_coordinateFrame_eq_inverseChart p _ hz]
  rfl

/-- The actual chart density is the absolute determinant in a metric orthonormal frame. -/
theorem metricDensity_eq_abs_chartFrameDet (g : SmoothMetric M) (p : M)
    (z : Plane) (hz : z ∈ (extChartAt model p).target) :
    letI _angularChartMetric : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∀ b : OrthonormalBasis (Fin 2) ℝ (TangentSpace model ((extChartAt model p).symm z)),
      metricDensity g p z = |(orthonormalCoordinateMatrix b
        (EuclideanSpace.basisFun (Fin 2) ℝ) (chartTangentEquiv p z hz)).det| := by
  let _angularChartMetric : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro b
  unfold metricDensity
  simp_rw [metricComponent_eq_chartTangentEquiv_inner g p z hz]
  simpa only [EuclideanSpace.basisFun_apply, ContinuousLinearEquiv.coe_coe] using sqrt_gramDet_linearMap b
    (EuclideanSpace.basisFun (Fin 2) ℝ) (chartTangentEquiv p z hz)

/-- The actual densitized chart field on the true chart target. -/
theorem densitizedChartField_eq_metricDensity_smul (g : SmoothMetric M) (p : M)
    (X : ∀ y : M, TangentSpace model y) {z : Plane}
    (hz : z ∈ (extChartAt model p).target) :
    letI _angularChartMetric : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    densitizedChartField g p X z = metricDensity g p z •
      (chartTangentEquiv p z hz).symm (X ((extChartAt model p).symm z)) := by
  let _angularChartMetric : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let U : Opens Plane := ⟨(extChartAt model p).target, isOpen_extChartAt_target p⟩
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  let H : U → Plane := fun w ↦ metricDensity g p w •
    τ.continuousLinearMapAt ℝ ((extChartAt model p).symm w)
      (X ((extChartAt model p).symm w))
  have h : densitizedChartField g p X z = H ⟨z,hz⟩ :=
    Subtype.val_injective.extend_apply H 0 ⟨z,hz⟩
  rw [h]
  change metricDensity g p z • τ.continuousLinearMapAt ℝ ((extChartAt model p).symm z)
    (X ((extChartAt model p).symm z)) = _
  apply congrArg (fun q : Plane ↦ metricDensity g p z • q)
  have hx : (extChartAt model p).symm z ∈ τ.baseSet := by
    simpa only [τ,TangentBundle.trivializationAt_baseSet,extChartAt_source] using
      (extChartAt model p).map_target hz
  exact (congrFun (Trivialization.coe_continuousLinearEquivAt_eq τ hx)
    (X ((extChartAt model p).symm z))).symm

/-- The density-weighted coordinate pairing is the signed metric angular pairing. -/
theorem densitizedChartField_pairing_eq_frameRotation (g : SmoothMetric M) (p : M)
    (X : ∀ y : M, TangentSpace model y) (z : Plane)
    (hz : z ∈ (extChartAt model p).target) (v : Plane) :
    letI _angularChartMetric : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∀ b : OrthonormalBasis (Fin 2) ℝ (TangentSpace model ((extChartAt model p).symm z)),
      let c := EuclideanSpace.basisFun (Fin 2) ℝ
      let D := (orthonormalCoordinateMatrix b c (chartTangentEquiv p z hz)).det
      inner ℝ (densitizedChartField g p X z) v =
        -(|D| / D) * inner ℝ (X ((extChartAt model p).symm z))
          (frameRotation b (chartTangentEquiv p z hz (frameRotation c v))) := by
  let _angularChartMetric : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro b
  rw [densitizedChartField_eq_metricDensity_smul g p X hz,real_inner_smul_left]
  have h := sqrt_gramDet_mul_inner_inverse b (EuclideanSpace.basisFun (Fin 2) ℝ)
    (chartTangentEquiv p z hz) (X ((extChartAt model p).symm z)) v
  rw [show Real.sqrt (Matrix.of (fun i j : Fin 2 ↦ inner ℝ
      (chartTangentEquiv p z hz ((EuclideanSpace.basisFun (Fin 2) ℝ) i))
      (chartTangentEquiv p z hz ((EuclideanSpace.basisFun (Fin 2) ℝ) j)))).det =
      metricDensity g p z by
        unfold metricDensity
        simp_rw [metricComponent_eq_chartTangentEquiv_inner g p z hz]
        simp only [EuclideanSpace.basisFun_apply]] at h
  simpa only [frameRotation_apply] using h

end CriticalPoint
