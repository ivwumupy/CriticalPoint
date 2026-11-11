module

public import CriticalPoint.Geometry.MetricChristoffel
import CriticalPoint.Geometry.Gradient
public import CriticalPoint.Geometry.ConnectionCoordinates
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# The actual scalar Laplacian in coordinates

For any smooth scalar function and actual smooth metric, the trace Laplacian
is the inverse coordinate metric contracted with its coordinate second
partials minus the actual Christoffel correction. The formula holds at every
point of the true chart target, not just its center. It installs exactly the
Riemannian bundle of the input metric, and the canonical coordinate frame is
not assumed orthonormal or metric-isometric.

Metric compatibility and musical duality express a Hessian pairing as the
second directional derivative minus the differential applied to the connection
of the test field. The genuine open chart-target germ and the inverse-chart
chain rule identify these scalar derivatives with iterated coordinate
partials. The actual connection coefficients are those already proved in
`Geometry.MetricChristoffel`. Finally, transport the model basis through the
actual tangent trivialization. A two-dimensional Gram polynomial computes the
trace of any endomorphism; positive definiteness permits division by the Gram
determinant, giving the literal inverse-metric contraction. The directional
Hessian-pairing and actual coordinate-frame trace identities are public for
reuse in isothermal pullback and tracefree component variational calculations;
neither requires an orthonormal coordinate frame.

Source: standard Riemannian coordinate calculus, applied to the exact gradient,
Hessian and trace definitions of `Geometry.Surface`. The scalar pairing and
Gram-trace reductions follow the earlier curvature-invariant-topology scratch
handoff. This supplies the Laplacian identity used for the coordinate finite-jet
analysis in Gu–Yau's genericity argument, not a genericity conclusion itself.
-/

open Bundle Filter Manifold Module
open scoped Manifold ContDiff Topology BigOperators

noncomputable section
namespace CriticalPoint

private theorem trace_mul_gramDet
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (b : Basis (Fin 2) ℝ V) (L : V →ₗ[ℝ] V) :
    LinearMap.trace ℝ V L *
        (inner ℝ (b 0) (b 0) * inner ℝ (b 1) (b 1) -
          inner ℝ (b 0) (b 1) * inner ℝ (b 1) (b 0)) =
      inner ℝ (b 1) (b 1) * inner ℝ (L (b 0)) (b 0) -
        inner ℝ (b 0) (b 1) * inner ℝ (L (b 1)) (b 0) -
        inner ℝ (b 1) (b 0) * inner ℝ (L (b 0)) (b 1) +
        inner ℝ (b 0) (b 0) * inner ℝ (L (b 1)) (b 1) := by
  have hL (i : Fin 2) : L (b i) =
      b.repr (L (b i)) 0 • b 0 + b.repr (L (b i)) 1 • b 1 := by
    simpa only [Fin.sum_univ_two] using (b.sum_repr (L (b i))).symm
  conv_rhs => rw [hL 0, hL 1]
  simp only [inner_add_left, real_inner_smul_left]
  rw [LinearMap.trace_eq_matrix_trace ℝ b]
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, LinearMap.toMatrix_apply]
  ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

attribute [local instance] connectionCoordinatesMetricC1

section Metric
variable [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

/-- Actual metric-compatible Hessian pairing in arbitrary smooth field directions. -/
public theorem hessian_pairing_directional
    (u : M → ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u)
    (X Y : ∀ y : M, TangentSpace model y) {x : M}
    (hY : ContMDiffAt model model.tangent ∞ (fun y ↦ (Y y : TangentBundle model M)) x) :
    inner ℝ (hessian u x (X x)) (Y x) =
      mvfderiv model (fun y ↦ mvfderiv model u y (Y y)) x (X x) -
        mvfderiv model u x
          (CovariantDerivative.leviCivitaConnection model M Y x (X x)) := by
  have hg := (gradient_contMDiff u hu x).mdifferentiableAt (by simp)
  have h := (CovariantDerivative.isMetricCompatible_leviCivitaConnection model (M := M)).mvfderiv_inner_eq
    X hg (hY.mdifferentiableAt (by simp))
  have hpair (y : M) (v : TangentSpace model y) :
      inner ℝ (gradient u y) v = mvfderiv model u y v :=
    InnerProductSpace.toDual_symm_apply
  simp_rw [hpair] at h
  change _ = inner ℝ (hessian u x (X x)) (Y x) + _ at h
  linarith
end Metric

private theorem hessian_coordinate_pairing (g : SmoothMetric M) (p : M) (u : M → ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) {z : Plane}
    (hz : z ∈ (extChartAt model p).target) (i j : Fin 2) :
    let _g : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    let x := (extChartAt model p).symm z
    inner ℝ (hessian u x (coordinateFrame p i x)) (coordinateFrame p j x) =
      coordinatePartial (fun w ↦ coordinatePartial (u ∘ (extChartAt model p).symm) w j) z i -
        ∑ k : Fin 2, coordinateChristoffel g p z k i j *
          coordinatePartial (u ∘ (extChartAt model p).symm) z k := by
  let _g : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let x := (extChartAt model p).symm z
  have hx : x ∈ (extChartAt model p).source := (extChartAt model p).map_target hz
  have hY := coordinateFrame_contMDiffAt p j hx
  have hf : MDifferentiableAt model 𝓘(ℝ, ℝ)
      (fun y ↦ mvfderiv model u y (coordinateFrame p j y)) x := by
    have h := ((gradient_contMDiff u hu x).inner_bundle (IB := model) hY).mdifferentiableAt (by simp)
    have hpair : (fun y ↦ inner ℝ (gradient u y) (coordinateFrame p j y)) =
        (fun y ↦ mvfderiv model u y (coordinateFrame p j y)) := by
      funext y
      exact InnerProductSpace.toDual_symm_apply
    rwa [hpair] at h
  have heq : (fun w ↦ coordinatePartial (u ∘ (extChartAt model p).symm) w j) =ᶠ[𝓝 z]
      ((fun y ↦ mvfderiv model u y (coordinateFrame p j y)) ∘ (extChartAt model p).symm) := by
    filter_upwards [(isOpen_extChartAt_target (I := model) p).mem_nhds hz] with w hw
    exact coordinatePartial_comp_inverseChart p u hw ((hu _).mdifferentiableAt (by simp)) j
  have hsecond :
      coordinatePartial (fun w ↦ coordinatePartial (u ∘ (extChartAt model p).symm) w j) z i =
        mvfderiv model (fun y ↦ mvfderiv model u y (coordinateFrame p j y)) x (coordinateFrame p i x) := by
    change (fderiv ℝ (fun w ↦ coordinatePartial (u ∘ (extChartAt model p).symm) w j) z)
      (EuclideanSpace.single i 1) = _
    rw [heq.fderiv_eq]
    exact coordinatePartial_comp_inverseChart p _ hz hf i
  have hcor : mvfderiv model u x
      (CovariantDerivative.leviCivitaConnection model M (coordinateFrame p j) x (coordinateFrame p i x)) =
        ∑ k : Fin 2, coordinateChristoffel g p z k i j *
          coordinatePartial (u ∘ (extChartAt model p).symm) z k := by
    rw [covariantDerivative_coordinateFrame g p hz i j, map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_smul, smul_eq_mul,
      coordinatePartial_comp_inverseChart p u hz ((hu _).mdifferentiableAt (by simp)) k]
  dsimp only
  rw [hessian_pairing_directional u hu (coordinateFrame p i) (coordinateFrame p j) hY,
    ← hsecond, hcor]

/-- Trace contraction by the actual inverse metric in the nonorthonormal coordinate frame. -/
public theorem trace_coordinateFrame (g : SmoothMetric M) (p : M) {z : Plane}
    (hz : z ∈ (extChartAt model p).target) :
    let _g : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    let x := (extChartAt model p).symm z
    ∀ L : TangentSpace model x →ₗ[ℝ] TangentSpace model x,
      LinearMap.trace ℝ (TangentSpace model x) L =
        ∑ i : Fin 2, ∑ j : Fin 2, coordinateMetricInverse g p z i j *
          inner ℝ (L (coordinateFrame p i x)) (coordinateFrame p j x) := by
  classical
  let _g : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let x := (extChartAt model p).symm z
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  have hx : x ∈ (extChartAt model p).source := (extChartAt model p).map_target hz
  have hxτ : x ∈ τ.baseSet := by
    simpa only [τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hx
  let b : Basis (Fin 2) ℝ (TangentSpace model x) :=
    τ.basisAt (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis hxτ
  have hb (i : Fin 2) : b i = coordinateFrame p i x := by
    simp only [b, Trivialization.basisAt, Basis.map_apply,
      Trivialization.linearEquivAt_symm_apply, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply, coordinateFrame]
    exact (Trivialization.symmL_apply τ hxτ _).symm
  have hG (i j : Fin 2) : metricComponent g p i j z = inner ℝ (b i) (b j) := by
    rw [metricComponent_eq_coordinateFrame_inner g p i j hz, hb i, hb j]
  dsimp only
  intro L
  have htrace := trace_mul_gramDet b L
  have hdet : Matrix.det (Matrix.of (fun i j : Fin 2 ↦ metricComponent g p i j z)) ≠ 0 :=
    (metricComponent_posDef g p hz).det_pos.ne'
  have hsym : metricComponent g p 0 1 z = metricComponent g p 1 0 z := by
    rw [hG, hG, real_inner_comm]
  simp only [← hG] at htrace
  simp only [Fin.sum_univ_two]
  change LinearMap.trace ℝ (TangentSpace model x) L =
    (Matrix.det (Matrix.of (fun i j : Fin 2 ↦ metricComponent g p i j z)))⁻¹ *
        metricComponent g p 1 1 z * inner ℝ (L (coordinateFrame p 0 x)) (coordinateFrame p 0 x) +
      (Matrix.det (Matrix.of (fun i j : Fin 2 ↦ metricComponent g p i j z)))⁻¹ *
        (-metricComponent g p 0 1 z) * inner ℝ (L (coordinateFrame p 0 x)) (coordinateFrame p 1 x) +
      ((Matrix.det (Matrix.of (fun i j : Fin 2 ↦ metricComponent g p i j z)))⁻¹ *
        (-metricComponent g p 1 0 z) * inner ℝ (L (coordinateFrame p 1 x)) (coordinateFrame p 0 x) +
      (Matrix.det (Matrix.of (fun i j : Fin 2 ↦ metricComponent g p i j z)))⁻¹ *
        metricComponent g p 0 0 z * inner ℝ (L (coordinateFrame p 1 x)) (coordinateFrame p 1 x))
  rw [← hb 0, ← hb 1]
  simp only [Matrix.det_fin_two, Matrix.of_apply] at hdet ⊢
  field_simp [hdet]
  rw [← hsym] at htrace ⊢
  nlinarith [htrace]

/-- The actual trace Laplacian is the inverse-Gram contraction of coordinate
second derivatives minus the actual Christoffel correction, on the full true
chart target. No orthonormal-coordinate assumption is made. -/
public theorem laplacian_coordinate_formula (g : SmoothMetric M) (p : M) (u : M → ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) {z : Plane}
    (hz : z ∈ (extChartAt model p).target) :
    let _g : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    laplacian u ((extChartAt model p).symm z) =
      ∑ i : Fin 2, ∑ j : Fin 2, coordinateMetricInverse g p z i j *
        (coordinatePartial (fun w ↦ coordinatePartial (u ∘ (extChartAt model p).symm) w j) z i -
          ∑ k : Fin 2, coordinateChristoffel g p z k i j *
            coordinatePartial (u ∘ (extChartAt model p).symm) z k) := by
  let _g : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  rw [laplacian, trace_coordinateFrame g p hz]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [ContinuousLinearMap.coe_coe, hessian_coordinate_pairing g p u hu hz i j]

end CriticalPoint
