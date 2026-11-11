module

public import CriticalPoint.Geometry.ChartVectorField
import CriticalPoint.Geometry.ConnectionCoordinates
import CriticalPoint.Geometry.Gradient
import CriticalPoint.Geometry.MetricDensityDerivative
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.LinearAlgebra.Trace

/-!
# Pointwise densitized coordinate divergence

For the original smooth metric g and a section X which is manifold-differentiable
only at q = chart.symm z, with z in the true chart target, the metric density
times the actual trace of its Levi-Civita derivative equals the trace of the
actual densitized chart-field derivative. No support, global regularity of X,
compactness, Borel or nonemptiness assumption is needed. The original metric,
norms, modules and atlas are retained through the explicit g bundle.

The public densitized field is a literal true-target zero extension. Its open
target germ, pointwise section coordinates and the genuine inverse-chart chain
first give an actual HasFDerivAt, before any totalized fderiv is manipulated.
Write A for the canonical coordinate representative of X and fix F = A(z).
Finite basis expansion and actual connection add/constant-smul laws identify
the correction in covariantDerivative_coordinates with the derivative of the
canonical field Z(y) = τ.symmL y F. Actual linear frame conjugacy then gives
trace(LC X) = trace(DA) + trace(LC Z). No frame isometry, normal coordinates,
parallel-field assumption or arbitrary-frame commutation is used.

The derivative of rho times A is rho times DA plus the rank-one map Dρ • A(z).
Its rank-one trace is Dρ(F), which fderiv_metricDensity identifies with
rho times trace(LC Z). This yields the stated pointwise identity. Specializing
to the original metric's smooth gradient gives the coordinate form of the
actual Laplacian, not a supplied div-grad law.

Source: the standard coordinate-density formula underlying the Gu–Yau surface
integration-by-parts argument. Global support, integration and critical-point
limits remain separate obligations.
-/

open Bundle Filter Manifold Module TopologicalSpace
open scoped Manifold ContDiff Topology BigOperators

noncomputable section
namespace CriticalPoint

private lemma trace_smul_add_smulRight (c : ℝ) (A : Plane →L[ℝ] Plane)
    (f : Plane →L[ℝ] ℝ) (v : Plane) :
    LinearMap.trace ℝ Plane (c • A + f.smulRight v).toLinearMap =
      c * LinearMap.trace ℝ Plane A.toLinearMap + f v := by
  change LinearMap.trace ℝ Plane (c • A.toLinearMap + f.toLinearMap.smulRight v) = _
  simp only [map_add, map_smul, LinearMap.trace_smulRight, smul_eq_mul]
  rfl

private lemma trace_of_coordinate_decomposition {V : Type*} [AddCommGroup V] [Module ℝ V]
    (e : V ≃ₗ[ℝ] Plane) (L K : V →ₗ[ℝ] V) (A : Plane →ₗ[ℝ] Plane)
    (h : ∀ v : Plane, e (L (e.symm v)) = A v + e (K (e.symm v))) :
    LinearMap.trace ℝ V L = LinearMap.trace ℝ Plane A + LinearMap.trace ℝ V K := by
  have heq : e.conj L = A + e.conj K := by
    apply LinearMap.ext
    intro v
    exact h v
  calc
    LinearMap.trace ℝ V L = LinearMap.trace ℝ Plane (e.conj L) :=
      (LinearMap.trace_conj' L e).symm
    _ = LinearMap.trace ℝ Plane A + LinearMap.trace ℝ Plane (e.conj K) := by
      rw [heq, map_add]
    _ = LinearMap.trace ℝ Plane A + LinearMap.trace ℝ V K := by
      rw [LinearMap.trace_conj']


variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

attribute [local instance] connectionCoordinatesMetricC1

private lemma coordinateFrame_contMDiffAt (p : M) (v : Plane) {x : M}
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

private lemma coordinateFrame_eq_inverseChart (p : M) (v : Plane) {z : Plane}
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

private lemma fderiv_comp_inverseChart (p : M) (f : M → Plane) {z : Plane}
    (hz : z ∈ (extChartAt model p).target)
    (hf : MDifferentiableAt model model f ((extChartAt model p).symm z)) (v : Plane) :
    fderiv ℝ (f ∘ (extChartAt model p).symm) z v =
      mvfderiv model f ((extChartAt model p).symm z)
        ((trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ
          ((extChartAt model p).symm z) v) := by
  have hc := (contMDiffOn_extChartAt_symm (n := ∞) p z hz).contMDiffAt
    ((isOpen_extChartAt_target (I := model) p).mem_nhds hz)
  have h := mvfderiv_comp_apply z hf (hc.mdifferentiableAt (by simp))
    ((NormedSpace.fromTangentSpace z).symm v)
  simpa only [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
    ← coordinateFrame_eq_inverseChart p v hz] using h

private lemma coordinate_comp_differentiableAt (p : M)
    (X : ∀ y : M, TangentSpace model y) {z : Plane}
    (hz : z ∈ (extChartAt model p).target)
    (hX : MDifferentiableAt model model.tangent (fun y ↦ (X y : TangentBundle model M))
      ((extChartAt model p).symm z)) :
    let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
    DifferentiableAt ℝ (fun w ↦
      (τ (TotalSpace.mk' Plane ((extChartAt model p).symm w)
        (X ((extChartAt model p).symm w)))).2) z := by
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  have hbase : (extChartAt model p).symm z ∈ τ.baseSet := by
    simpa only [τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt model p).map_target hz
  have hC := (τ.mdifferentiableAt_section_iff model X hbase).mp hX
  have hi := (contMDiffOn_extChartAt_symm (n := ∞) p z hz).contMDiffAt
    ((isOpen_extChartAt_target (I := model) p).mem_nhds hz)
  exact (hC.comp z (hi.mdifferentiableAt (by simp))).differentiableAt

private lemma actual_field_on_target (g : SmoothMetric M) (p : M)
    (X : ∀ y : M, TangentSpace model y) {z : Plane}
    (hz : z ∈ (extChartAt model p).target) :
    letI _divergenceCoordinatesMetricG :
        RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    densitizedChartField g p X z = metricDensity g p z •
      (trivializationAt Plane (TangentSpace model : M → Type _) p).continuousLinearMapAt ℝ
        ((extChartAt model p).symm z) (X ((extChartAt model p).symm z)) := by
  let _divergenceCoordinatesMetricG :
      RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let U : Opens Plane := ⟨(extChartAt model p).target, isOpen_extChartAt_target p⟩
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  let H : U → Plane := fun w ↦ metricDensity g p w •
    τ.continuousLinearMapAt ℝ ((extChartAt model p).symm w)
      (X ((extChartAt model p).symm w))
  change Subtype.val.extend H 0 z = H ⟨z, hz⟩
  exact Subtype.val_injective.extend_apply H 0 ⟨z, hz⟩

private lemma actual_field_eq_eventually (g : SmoothMetric M) (p : M)
    (X : ∀ y : M, TangentSpace model y) {z : Plane}
    (hz : z ∈ (extChartAt model p).target) :
    letI _divergenceCoordinatesMetricG :
        RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
    densitizedChartField g p X =ᶠ[𝓝 z] (fun w ↦ metricDensity g p w •
      (τ (TotalSpace.mk' Plane ((extChartAt model p).symm w)
        (X ((extChartAt model p).symm w)))).2) := by
  let _divergenceCoordinatesMetricG :
      RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  filter_upwards [(isOpen_extChartAt_target (I := model) p).mem_nhds hz] with w hw
  rw [actual_field_on_target g p X hw]
  have hbase : (extChartAt model p).symm w ∈ τ.baseSet := by
    simpa only [τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt model p).map_target hw
  exact congrArg (fun v : Plane ↦ metricDensity g p w • v)
    (τ.continuousLinearMapAt_apply_of_mem ℝ hbase (X ((extChartAt model p).symm w)))

private lemma actual_field_hasFDerivAt (g : SmoothMetric M) (p : M)
    (X : ∀ y : M, TangentSpace model y) {z : Plane}
    (hz : z ∈ (extChartAt model p).target)
    (hX : MDifferentiableAt model model.tangent (fun y ↦ (X y : TangentBundle model M))
      ((extChartAt model p).symm z)) :
    letI _divergenceCoordinatesMetricG :
        RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
    let A := fun w ↦ (τ (TotalSpace.mk' Plane ((extChartAt model p).symm w)
      (X ((extChartAt model p).symm w)))).2
    HasFDerivAt (densitizedChartField g p X)
      (metricDensity g p z • fderiv ℝ A z +
        (fderiv ℝ (metricDensity g p) z).smulRight (A z)) z := by
  let _divergenceCoordinatesMetricG :
      RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  let A := fun w ↦ (τ (TotalSpace.mk' Plane ((extChartAt model p).symm w)
    (X ((extChartAt model p).symm w)))).2
  have hA : DifferentiableAt ℝ A z := coordinate_comp_differentiableAt p X hz hX
  have hρ : DifferentiableAt ℝ (metricDensity g p) z :=
    ((metricDensity_pos_and_contDiffOn g p).2.contDiffAt
      ((isOpen_extChartAt_target (I := model) p).mem_nhds hz)).differentiableAt (by simp)
  have hp : HasFDerivAt (fun w ↦ metricDensity g p w • A w)
      (metricDensity g p z • fderiv ℝ A z +
        (fderiv ℝ (metricDensity g p) z).smulRight (A z)) z :=
    hρ.hasFDerivAt.smul hA.hasFDerivAt
  exact hp.congr_of_eventuallyEq (actual_field_eq_eventually g p X hz)


section Riemannian
variable [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

local notation "∇" => CovariantDerivative.leviCivitaConnection model M

private lemma covariantDerivative_fixedFrame (p : M)
    (X : ∀ y : M, TangentSpace model y) {q : M}
    (hq : q ∈ (extChartAt model p).source)
    (hX : MDifferentiableAt model model.tangent (fun y ↦ (X y : TangentBundle model M)) q)
    (u : TangentSpace model q) :
    let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
    let F := τ.linearMapAt ℝ q (X q)
    let Z := fun y ↦ τ.symmL ℝ y F
    τ.linearMapAt ℝ q (∇ X q u) =
      mvfderiv model (fun y ↦ (τ (TotalSpace.mk' Plane y (X y))).2) q u +
        τ.linearMapAt ℝ q (∇ Z q u) := by
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let F := τ.linearMapAt ℝ q (X q)
  let Z := fun y ↦ τ.symmL ℝ y F
  let S (i : Fin 2) (y : M) : TangentSpace model y := τ.symmL ℝ y (b i)
  have hbase : q ∈ τ.baseSet := by
    simpa only [τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hq
  have hS (i : Fin 2) : MDifferentiableAt model model.tangent
      (fun y ↦ (S i y : TangentBundle model M)) q :=
    (coordinateFrame_contMDiffAt p (b i) hq).mdifferentiableAt (by simp)
  have hZsum : Z = (b.repr F 0) • S 0 + (b.repr F 1) • S 1 := by
    funext y
    simpa only [Z, S, Fin.sum_univ_two, map_add, map_smul, Pi.add_apply, Pi.smul_apply] using
      congrArg (τ.symmL ℝ y) (b.sum_repr F).symm
  have hLCZ : ∇ Z q = (b.repr F 0) • ∇ (S 0) q + (b.repr F 1) • ∇ (S 1) q := by
    rw [hZsum, (∇).isCovariantDerivativeOnUniv.add
      ((hS 0).smul_const_section (a := b.repr F 0))
      ((hS 1).smul_const_section (a := b.repr F 1)),
      (∇).isCovariantDerivativeOnUniv.smul_const (b.repr F 0) (hS 0),
      (∇).isCovariantDerivativeOnUniv.smul_const (b.repr F 1) (hS 1)]
  have hZcoord : τ.linearMapAt ℝ q (∇ Z q u) =
      ∑ i : Fin 2, b.repr F i •
        τ.linearMapAt ℝ q (∇ (fun y ↦ τ.symmL ℝ y (b i)) q u) := by
    rw [hLCZ]
    simp only [add_apply, smul_apply, map_add, map_smul, Fin.sum_univ_two, S]
  change τ.linearMapAt ℝ q (∇ X q u) =
    mvfderiv model (fun y ↦ (τ (TotalSpace.mk' Plane y (X y))).2) q u +
      τ.linearMapAt ℝ q (∇ Z q u)
  rw [hZcoord]
  exact covariantDerivative_coordinates τ b X hbase hX u


private lemma trace_covariantDerivative_coordinates (p : M)
    (X : ∀ y : M, TangentSpace model y) {z : Plane}
    (hz : z ∈ (extChartAt model p).target)
    (hX : MDifferentiableAt model model.tangent (fun y ↦ (X y : TangentBundle model M))
      ((extChartAt model p).symm z)) :
    let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
    let q := (extChartAt model p).symm z
    let A := fun w ↦ (τ (TotalSpace.mk' Plane ((extChartAt model p).symm w)
      (X ((extChartAt model p).symm w)))).2
    let F := τ.linearMapAt ℝ q (X q)
    let Z := fun y ↦ τ.symmL ℝ y F
    LinearMap.trace ℝ (TangentSpace model q) (∇ X q).toLinearMap =
      LinearMap.trace ℝ Plane (fderiv ℝ A z).toLinearMap +
        LinearMap.trace ℝ (TangentSpace model q) (∇ Z q).toLinearMap := by
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  let q := (extChartAt model p).symm z
  let A := fun w ↦ (τ (TotalSpace.mk' Plane ((extChartAt model p).symm w)
    (X ((extChartAt model p).symm w)))).2
  let F := τ.linearMapAt ℝ q (X q)
  let Z := fun y ↦ τ.symmL ℝ y F
  have hq : q ∈ (extChartAt model p).source := (extChartAt model p).map_target hz
  have hbase : q ∈ τ.baseSet := by
    simpa only [τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hq
  let e := τ.linearEquivAt ℝ q hbase
  have he (u : TangentSpace model q) : e u = τ.linearMapAt ℝ q u := by
    change (τ.linearEquivAt ℝ q hbase) u = τ.linearMapAt ℝ q u
    rw [τ.linearMapAt_def_of_mem hbase]
    rfl
  have he_symm (v : Plane) : e.symm v = τ.symmL ℝ q v := by
    change (τ.linearEquivAt ℝ q hbase).symm v = τ.symmL ℝ q v
    rw [Trivialization.linearEquivAt_symm_apply, τ.symmL_apply hbase]
  have hC := (τ.mdifferentiableAt_section_iff model X hbase).mp hX
  have hD (v : Plane) : fderiv ℝ A z v =
      mvfderiv model (fun y ↦ (τ (TotalSpace.mk' Plane y (X y))).2) q
        (τ.symmL ℝ q v) :=
    fderiv_comp_inverseChart p (fun y ↦ (τ (TotalSpace.mk' Plane y (X y))).2) hz hC v
  have hc (v : Plane) : e (∇ X q (e.symm v)) =
      fderiv ℝ A z v + e (∇ Z q (e.symm v)) := by
    simpa only [he, he_symm, hD] using
      covariantDerivative_fixedFrame p X hq hX (τ.symmL ℝ q v)
  exact trace_of_coordinate_decomposition e (∇ X q).toLinearMap
    (∇ Z q).toLinearMap (fderiv ℝ A z).toLinearMap hc

end Riemannian

/-- The original metric density times the actual divergence equals the trace of
 the actual densitized chart-field derivative at a true target point. -/
public theorem metricDensity_mul_trace_covariantDerivative (g : SmoothMetric M) (p : M)
    (X : ∀ y : M, TangentSpace model y) {z : Plane}
    (hz : z ∈ (extChartAt model p).target) :
    letI _divergenceCoordinatesMetricG :
        RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    let q := (extChartAt model p).symm z
    MDifferentiableAt model model.tangent (fun y ↦ (X y : TangentBundle model M)) q →
      metricDensity g p z * LinearMap.trace ℝ (TangentSpace model q)
          (CovariantDerivative.leviCivitaConnection model M X q).toLinearMap =
        LinearMap.trace ℝ Plane (fderiv ℝ (densitizedChartField g p X) z).toLinearMap := by
  let _divergenceCoordinatesMetricG :
      RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  intro hX
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  let q := (extChartAt model p).symm z
  let A := fun w ↦ (τ (TotalSpace.mk' Plane ((extChartAt model p).symm w)
    (X ((extChartAt model p).symm w)))).2
  let F := τ.linearMapAt ℝ q (X q)
  have hbase : q ∈ τ.baseSet := by
    simpa only [τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt model p).map_target hz
  have hAF : A z = F := (congrFun (τ.coe_linearMapAt_of_mem hbase) (X q)).symm
  have hd : HasFDerivAt (densitizedChartField g p X)
      (metricDensity g p z • fderiv ℝ A z +
        (fderiv ℝ (metricDensity g p) z).smulRight (A z)) z :=
    actual_field_hasFDerivAt g p X hz hX
  have ht := trace_covariantDerivative_coordinates p X hz hX
  have hρ := fderiv_metricDensity g p hz F
  rw [hd.fderiv, trace_smul_add_smulRight, hAF, hρ, ht, mul_add]


end CriticalPoint
