module

public import CriticalPoint.Geometry.MetricComponentPosDef
public import CriticalPoint.Geometry.MetricComponentSmoothness
public import CriticalPoint.Geometry.CoordinateFrameBracket
import CriticalPoint.Geometry.ConnectionCoordinates
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Christoffel coefficients of the actual smooth metric

The canonical chart frame is not assumed isometric. At a true chart-target
point, its Levi-Civita coefficients are the usual rational expressions in the
actual metric components and their first coordinate derivatives. The inverse
metric is defined by the explicit two-dimensional cofactor formula.

The proof transports scalar derivatives through the actual inverse chart,
uses the native Koszul formula and the commuting coordinate-frame theorem,
and solves the resulting Gram system using the positive metric determinant.
All metric-dependent constructions retain exactly the input metric's bundle.
This is the coordinate geometry required for the curvature/Laplacian finite-jet
formulas in Gu–Yau's genericity argument; no genericity result is asserted here.
-/

open Bundle Filter Manifold Matrix
open scoped Manifold ContDiff Topology BigOperators

noncomputable section
namespace CriticalPoint

/-- A coordinate partial derivative in the standard Euclidean model plane. -/
@[expose] public def coordinatePartial (f : Plane → ℝ) (z : Plane) (i : Fin 2) : ℝ :=
  fderiv ℝ f z (EuclideanSpace.single i 1)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

/-- The inverse actual metric matrix, written by cofactors and its determinant.
Only points in the true chart target are asserted to give an inverse. -/
@[expose] public def coordinateMetricInverse (g : SmoothMetric M) (p : M) (z : Plane) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (Matrix.det (fun i j : Fin 2 ↦ metricComponent g p i j z))⁻¹ •
    !![metricComponent g p 1 1 z, -metricComponent g p 0 1 z;
       -metricComponent g p 1 0 z, metricComponent g p 0 0 z]

/-- The finite rational coordinate formula for `Γᵏᵢⱼ`, with output index first. -/
@[expose] public def coordinateChristoffel (g : SmoothMetric M) (p : M) (z : Plane)
    (k i j : Fin 2) : ℝ :=
  (1 / 2 : ℝ) * ∑ l : Fin 2, coordinateMetricInverse g p z k l *
    (coordinatePartial (metricComponent g p j l) z i +
      coordinatePartial (metricComponent g p i l) z j -
      coordinatePartial (metricComponent g p i j) z l)

/-- The canonical coordinate frame, defined by the actual inverse tangent
trivialization rather than an orthonormal-frame choice. -/
@[expose] public def coordinateFrame (p : M) (i : Fin 2) (x : M) : TangentSpace model x :=
  (trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ x
    (EuclideanSpace.single i 1)

attribute [local instance] connectionCoordinatesMetricC1

/-- The cofactor formula agrees with the native matrix inverse. -/
public theorem coordinateMetricInverse_eq_inv (g : SmoothMetric M) (p : M) (z : Plane) :
    coordinateMetricInverse g p z = (Matrix.of (fun i j : Fin 2 ↦ metricComponent g p i j z))⁻¹ := by
  rw [Matrix.inv_def, Matrix.adjugate_fin_two]
  simp only [coordinateMetricInverse, Ring.inverse_eq_inv]
  rfl

/-- The actual inverse metric is a left inverse on the true chart target. -/
public theorem coordinateMetricInverse_mul_metric (g : SmoothMetric M) (p : M)
    {z : Plane} (hz : z ∈ (extChartAt model p).target) :
    coordinateMetricInverse g p z * Matrix.of (fun i j : Fin 2 ↦ metricComponent g p i j z) = 1 := by
  rw [coordinateMetricInverse_eq_inv]
  exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (metricComponent_posDef g p hz).det_pos.ne')

/-- The actual inverse metric is a right inverse on the true chart target. -/
public theorem metric_mul_coordinateMetricInverse (g : SmoothMetric M) (p : M)
    {z : Plane} (hz : z ∈ (extChartAt model p).target) :
    Matrix.of (fun i j : Fin 2 ↦ metricComponent g p i j z) * coordinateMetricInverse g p z = 1 := by
  rw [coordinateMetricInverse_eq_inv]
  exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (metricComponent_posDef g p hz).det_pos.ne')

private lemma coordinateConstant_contMDiffAt (p : M) (v : Plane) {x : M}
    (hx : x ∈ (extChartAt model p).source) :
    ContMDiffAt model model.tangent ∞
      (fun y ↦ TotalSpace.mk' Plane y
        ((trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ y v)) x := by
  let : IsManifold model (∞ + 1) M := by
    simpa using (inferInstance : IsManifold model ∞ M)
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  have hτ : x ∈ τ.baseSet := by
    simpa only [τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hx
  rw [τ.contMDiffAt_section_iff hτ]
  apply (contMDiffAt_const (c := v)).congr_of_eventuallyEq
  filter_upwards [τ.open_baseSet.mem_nhds hτ] with y hy
  change (τ ⟨y, τ.symmL ℝ y v⟩).2 = v
  rw [τ.symmL_apply hy]
  exact congrArg Prod.snd (τ.apply_mk_symm hy v)

/-- The canonical coordinate frame is smooth at every true chart-source point. -/
public theorem coordinateFrame_contMDiffAt (p : M) (i : Fin 2) {x : M}
    (hx : x ∈ (extChartAt model p).source) :
    ContMDiffAt model model.tangent ∞
      (fun y ↦ TotalSpace.mk' Plane y (coordinateFrame p i y)) x :=
  coordinateConstant_contMDiffAt p (EuclideanSpace.single i 1) hx

private lemma coordinateConstant_eq_inverseChart (p : M) (v : Plane) {z : Plane}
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

/-- Scalar coordinate partials are the actual manifold differential applied to
its canonical coordinate frame, only on the genuine inverse-chart domain. -/
public theorem coordinatePartial_comp_inverseChart (p : M) (f : M → ℝ) {z : Plane}
    (hz : z ∈ (extChartAt model p).target)
    (hf : MDifferentiableAt model 𝓘(ℝ, ℝ) f ((extChartAt model p).symm z)) (i : Fin 2) :
    coordinatePartial (f ∘ (extChartAt model p).symm) z i =
      mvfderiv model f ((extChartAt model p).symm z)
        (coordinateFrame p i ((extChartAt model p).symm z)) := by
  have hc := (contMDiffOn_extChartAt_symm (n := ∞) p z hz).contMDiffAt
    ((isOpen_extChartAt_target (I := model) p).mem_nhds hz)
  have h := mvfderiv_comp_apply z hf (hc.mdifferentiableAt (by simp))
    ((NormedSpace.fromTangentSpace z).symm (EuclideanSpace.single i 1))
  simpa only [coordinatePartial, coordinateFrame, mvfderiv_eq_fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply,
    ← coordinateConstant_eq_inverseChart p (EuclideanSpace.single i 1) hz] using h

/-- The literal metric components are the Gram matrix of the canonical frame. -/
public theorem metricComponent_eq_coordinateFrame_inner (g : SmoothMetric M) (p : M)
    (i j : Fin 2) {z : Plane} (hz : z ∈ (extChartAt model p).target) :
    let _metricChristoffelG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    metricComponent g p i j z =
      inner ℝ (coordinateFrame p i ((extChartAt model p).symm z))
        (coordinateFrame p j ((extChartAt model p).symm z)) := by
  let _metricChristoffelG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  change g.inner ((extChartAt model p).symm z)
    (mfderiv model model (extChartAt model p).symm z
      ((NormedSpace.fromTangentSpace z).symm (EuclideanSpace.single i 1)))
    (mfderiv model model (extChartAt model p).symm z
      ((NormedSpace.fromTangentSpace z).symm (EuclideanSpace.single j 1))) = _
  rw [← coordinateConstant_eq_inverseChart p (EuclideanSpace.single i 1) hz,
    ← coordinateConstant_eq_inverseChart p (EuclideanSpace.single j 1) hz]
  rfl

private lemma coordinatePartial_metricComponent (g : SmoothMetric M) (p : M)
    (i j k : Fin 2) {z : Plane} (hz : z ∈ (extChartAt model p).target) :
    let _metricChristoffelG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    coordinatePartial (metricComponent g p i j) z k =
      mvfderiv model (fun y ↦ inner ℝ (coordinateFrame p i y) (coordinateFrame p j y))
        ((extChartAt model p).symm z) (coordinateFrame p k ((extChartAt model p).symm z)) := by
  let _metricChristoffelG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  have heq : metricComponent g p i j =ᶠ[𝓝 z]
      ((fun y ↦ inner ℝ (coordinateFrame p i y) (coordinateFrame p j y)) ∘
        (extChartAt model p).symm) := by
    filter_upwards [(isOpen_extChartAt_target (I := model) p).mem_nhds hz] with w hw
    exact metricComponent_eq_coordinateFrame_inner g p i j hw
  have hx := (extChartAt model p).map_target hz
  have hi := coordinateFrame_contMDiffAt p i hx
  have hj := coordinateFrame_contMDiffAt p j hx
  have hf := (hi.inner_bundle (IB := model) hj).mdifferentiableAt (by simp)
  dsimp only [coordinatePartial]
  rw [heq.fderiv_eq]
  exact coordinatePartial_comp_inverseChart p _ hz hf k

private lemma coordinateKoszul (g : SmoothMetric M) (p : M) {z : Plane}
    (hz : z ∈ (extChartAt model p).target) (i j l : Fin 2) :
    let _metricChristoffelG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    let x := (extChartAt model p).symm z
    inner ℝ (CovariantDerivative.leviCivitaConnection model M
      (coordinateFrame p j) x (coordinateFrame p i x)) (coordinateFrame p l x) =
      (coordinatePartial (metricComponent g p j l) z i +
        coordinatePartial (metricComponent g p i l) z j -
        coordinatePartial (metricComponent g p i j) z l) / 2 := by
  let _metricChristoffelG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let x := (extChartAt model p).symm z
  have hx : x ∈ (extChartAt model p).source := (extChartAt model p).map_target hz
  have hD (a : Fin 2) := (coordinateFrame_contMDiffAt p a hx).mdifferentiableAt (by simp)
  have hK := (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection model (M := M)).apply_eq
    model (hD i) (hD j) (hD l)
  have hB (a b : Fin 2) : VectorField.mlieBracket model
      (coordinateFrame p a) (coordinateFrame p b) x = 0 :=
    mlieBracket_coordinateConstant_eq_zero p (EuclideanSpace.single a 1)
      (EuclideanSpace.single b 1) hx
  dsimp only
  rw [coordinatePartial_metricComponent g p j l i hz,
    coordinatePartial_metricComponent g p i l j hz,
    coordinatePartial_metricComponent g p i j l hz]
  simp only [hB, inner_zero_right, sub_zero, add_zero] at hK
  simpa only [real_inner_comm] using hK

/-- The actual connection paired with a canonical frame vector is the lowered
Christoffel formula. This scalar form supports curvature-jet differentiation. -/
public theorem inner_covariantDerivative_coordinateFrame (g : SmoothMetric M) (p : M)
    {z : Plane} (hz : z ∈ (extChartAt model p).target) (i j l : Fin 2) :
    let _metricChristoffelG : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let x := (extChartAt model p).symm z
    inner ℝ (CovariantDerivative.leviCivitaConnection model M
      (coordinateFrame p j) x (coordinateFrame p i x)) (coordinateFrame p l x) =
        (coordinatePartial (metricComponent g p j l) z i +
          coordinatePartial (metricComponent g p i l) z j -
          coordinatePartial (metricComponent g p i j) z l) / 2 :=
  coordinateKoszul g p hz i j l

/-- The canonical frame reconstructs every tangent vector in its true chart source. -/
public theorem coordinateFrame_sum (p : M) {x : M}
    (hx : x ∈ (extChartAt model p).source) (V : TangentSpace model x) :
    let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
    ∑ k : Fin 2, (τ.linearMapAt ℝ x V) k • coordinateFrame p k x = V := by
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  have hxτ : x ∈ τ.baseSet := by
    simpa only [τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hx
  have h := congrArg (τ.symmL ℝ x)
    ((EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr (τ.continuousLinearMapAt ℝ x V))
  change (∑ k : Fin 2, (τ.continuousLinearMapAt ℝ x V) k •
    τ.symmL ℝ x (EuclideanSpace.single k 1)) = V
  simpa only [map_sum, map_smul, EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply, Trivialization.symmL_continuousLinearMapAt τ hxτ] using h

private lemma metric_mulVec_coordinate (g : SmoothMetric M) (p : M) {z : Plane}
    (hz : z ∈ (extChartAt model p).target)
    (V : TangentSpace model ((extChartAt model p).symm z)) :
    let _metricChristoffelG : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
    let x := (extChartAt model p).symm z
    Matrix.of (fun i j : Fin 2 ↦ metricComponent g p i j z) *ᵥ
        (fun k ↦ (τ.linearMapAt ℝ x V) k) =
      (fun l ↦ inner ℝ V (coordinateFrame p l x)) := by
  let _metricChristoffelG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  let x := (extChartAt model p).symm z
  have hx : x ∈ (extChartAt model p).source := (extChartAt model p).map_target hz
  dsimp only
  ext l
  change (∑ k : Fin 2, metricComponent g p l k z * (τ.linearMapAt ℝ x V) k) = _
  calc
    _ = ∑ k : Fin 2, inner ℝ ((τ.linearMapAt ℝ x V) k • coordinateFrame p k x)
        (coordinateFrame p l x) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [metricComponent_eq_coordinateFrame_inner g p l k hz, real_inner_smul_left]
      rw [real_inner_comm (coordinateFrame p l x) (coordinateFrame p k x), mul_comm]
    _ = inner ℝ (∑ k : Fin 2, (τ.linearMapAt ℝ x V) k • coordinateFrame p k x)
        (coordinateFrame p l x) := (sum_inner _ _ _).symm
    _ = _ := by rw [coordinateFrame_sum p hx V]

/-- The actual Levi-Civita coefficients in the canonical coordinate frame equal
one-half the inverse metric contracted with its first coordinate derivatives.
The index `k` is the output coordinate; `i` is the direction and `j` the field. -/
public theorem covariantDerivative_coordinateChristoffel (g : SmoothMetric M) (p : M)
    {z : Plane} (hz : z ∈ (extChartAt model p).target) (k i j : Fin 2) :
    let _metricChristoffelG : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
    let x := (extChartAt model p).symm z
    (τ.linearMapAt ℝ x (CovariantDerivative.leviCivitaConnection model M
      (coordinateFrame p j) x (coordinateFrame p i x))) k = coordinateChristoffel g p z k i j := by
  let _metricChristoffelG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  let x := (extChartAt model p).symm z
  let V : TangentSpace model x := CovariantDerivative.leviCivitaConnection model M
    (coordinateFrame p j) x (coordinateFrame p i x)
  have hcoord : coordinateMetricInverse g p z *ᵥ
      (fun l ↦ inner ℝ V (coordinateFrame p l x)) =
        (fun l ↦ (τ.linearMapAt ℝ x V) l) := by
    rw [← metric_mulVec_coordinate g p hz V, Matrix.mulVec_mulVec,
      coordinateMetricInverse_mul_metric g p hz, Matrix.one_mulVec]
  dsimp only
  change (τ.linearMapAt ℝ x V) k = coordinateChristoffel g p z k i j
  rw [← congrFun hcoord k]
  change (∑ l : Fin 2, coordinateMetricInverse g p z k l *
      inner ℝ V (coordinateFrame p l x)) = _
  calc
    _ = ∑ l : Fin 2, coordinateMetricInverse g p z k l *
        ((coordinatePartial (metricComponent g p j l) z i +
          coordinatePartial (metricComponent g p i l) z j -
          coordinatePartial (metricComponent g p i j) z l) / 2) := by
      apply Finset.sum_congr rfl
      intro l _
      congr 1
      exact coordinateKoszul g p hz i j l
    _ = _ := by
      simp only [coordinateChristoffel, Fin.sum_univ_two]
      ring

/-- Vector-valued form of the actual coordinate Christoffel identity. -/
public theorem covariantDerivative_coordinateFrame (g : SmoothMetric M) (p : M)
    {z : Plane} (hz : z ∈ (extChartAt model p).target) (i j : Fin 2) :
    let _metricChristoffelG : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let x := (extChartAt model p).symm z
    CovariantDerivative.leviCivitaConnection model M
      (coordinateFrame p j) x (coordinateFrame p i x) =
      ∑ k : Fin 2, coordinateChristoffel g p z k i j • coordinateFrame p k x := by
  let _metricChristoffelG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let x := (extChartAt model p).symm z
  have hx : x ∈ (extChartAt model p).source := (extChartAt model p).map_target hz
  let V : TangentSpace model x := CovariantDerivative.leviCivitaConnection model M
    (coordinateFrame p j) x (coordinateFrame p i x)
  dsimp only
  change V = _
  calc
    V = ∑ k : Fin 2,
        ((trivializationAt Plane (TangentSpace model : M → Type _) p).linearMapAt ℝ x V) k •
          coordinateFrame p k x := (coordinateFrame_sum p hx V).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [covariantDerivative_coordinateChristoffel g p hz k i j]


end CriticalPoint
