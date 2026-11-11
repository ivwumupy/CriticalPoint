module

public import CriticalPoint.Geometry.MetricDensity
import CriticalPoint.Geometry.MetricComponentSmoothness
import CriticalPoint.Geometry.ConnectionCoordinates
import CriticalPoint.Geometry.CoordinateFrameBracket
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Derivative of the actual metric chart density

For the original smooth metric `g`, a true target point `z` of the chart at `p`
and any model vector `v`, differentiate `metricDensity g p` as the density times
the trace of the actual Levi-Civita derivative of the canonical coordinate
field `E_v`. The public statement installs exactly `g.toRiemannianMetric`;
there is no second metric, changed atlas, or supplied derivative identity.
No compactness, Borel structure or global inverse-chart regularity is needed.

The proof first identifies actual inverse-chart tangent vectors with canonical
inverse-trivialization vectors, on the genuine chart target. The scalar chain
rule uses this local inverse and true neighborhood germs. Native metric
compatibility and `mlieBracket_coordinateConstant_eq_zero`, through actual
Levi-Civita torsion-freeness, give the genuine coordinate Gram derivatives.
The commutation step is restricted to this canonical frame, not an arbitrary
compatible trivialization.

Transporting the model basis by the actual linear trivialization gives an
arbitrary (not assumed orthonormal) tangent basis. A Fin 2 Gram polynomial and
trace-to-matrix identity give `D det G = 2 det G * trace L`. Actual Gram
positivity permits the native square-root chain rule, leaving the factor
`metricDensity`. The trivialization is never assumed metric-isometric.
The reused C1 certificate only lowers the regularity of the same metric.

Source: the standard Riemannian coordinate-density identity, for this
project's exact `metricComponent` and `metricDensity` definitions, using
Mathlib's inverse-chart calculus and metric compatibility. This supplies a
local density factor for the Gu–Yau development, not yet a global divergence
or integration theorem.
-/

open Bundle Filter Manifold Module
open scoped Manifold ContDiff Topology BigOperators

noncomputable section
namespace CriticalPoint

private lemma gramDet_trace {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (b : Basis (Fin 2) ℝ V) (L : V →ₗ[ℝ] V) :
    inner ℝ (b 0) (b 0) * (inner ℝ (L (b 1)) (b 1) + inner ℝ (b 1) (L (b 1))) +
      inner ℝ (b 1) (b 1) * (inner ℝ (L (b 0)) (b 0) + inner ℝ (b 0) (L (b 0))) -
      (inner ℝ (b 0) (b 1) * (inner ℝ (L (b 1)) (b 0) + inner ℝ (b 1) (L (b 0))) +
       inner ℝ (b 1) (b 0) * (inner ℝ (L (b 0)) (b 1) + inner ℝ (b 0) (L (b 1)))) =
      2 * (inner ℝ (b 0) (b 0) * inner ℝ (b 1) (b 1) -
        inner ℝ (b 0) (b 1) * inner ℝ (b 1) (b 0)) * LinearMap.trace ℝ V L := by
  classical
  have hL (i : Fin 2) : L (b i) =
      b.repr (L (b i)) 0 • b 0 + b.repr (L (b i)) 1 • b 1 := by
    simpa only [Fin.sum_univ_two] using (b.sum_repr (L (b i))).symm
  conv_lhs => rw [hL 0, hL 1]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [LinearMap.trace_eq_matrix_trace ℝ b]
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, LinearMap.toMatrix_apply]
  ring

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

private lemma fderiv_comp_inverseChart (p : M) (f : M → ℝ) {z : Plane}
    (hz : z ∈ (extChartAt model p).target)
    (hf : MDifferentiableAt model 𝓘(ℝ, ℝ) f ((extChartAt model p).symm z)) (v : Plane) :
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

section Riemannian
variable [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

local notation "∇" => CovariantDerivative.leviCivitaConnection model M

private lemma coordinateFrame_covariant_symm (p : M) (v w : Plane) {x : M}
    (hx : x ∈ (extChartAt model p).source) :
    let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
    ∇ (fun y ↦ τ.symmL ℝ y v) x (τ.symmL ℝ x w) =
      ∇ (fun y ↦ τ.symmL ℝ y w) x (τ.symmL ℝ x v) := by
  have hv := (coordinateFrame_contMDiffAt p v hx).mdifferentiableAt (by simp)
  have hw := (coordinateFrame_contMDiffAt p w hx).mdifferentiableAt (by simp)
  have ht := (CovariantDerivative.torsion_eq_zero_iff (∇)).mp
    (CovariantDerivative.torsion_leviCivitaConnection_eq_zero model (M := M)) hv hw
  rw [mlieBracket_coordinateConstant_eq_zero p v w hx] at ht
  exact (sub_eq_zero.mp ht).symm

private lemma coordinateInner_fderiv (p : M) (a b v : Plane) {z : Plane}
    (hz : z ∈ (extChartAt model p).target) :
    let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
    let x := (extChartAt model p).symm z
    fderiv ℝ (fun w ↦ inner ℝ
        (τ.symmL ℝ ((extChartAt model p).symm w) a)
        (τ.symmL ℝ ((extChartAt model p).symm w) b)) z v =
      inner ℝ (∇ (fun y ↦ τ.symmL ℝ y v) x (τ.symmL ℝ x a)) (τ.symmL ℝ x b) +
        inner ℝ (τ.symmL ℝ x a) (∇ (fun y ↦ τ.symmL ℝ y v) x (τ.symmL ℝ x b)) := by
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  let x := (extChartAt model p).symm z
  have hx : x ∈ (extChartAt model p).source := (extChartAt model p).map_target hz
  have ha := coordinateFrame_contMDiffAt p a hx
  have hb := coordinateFrame_contMDiffAt p b hx
  have hinner := (ha.inner_bundle (IB := model) hb).mdifferentiableAt (by simp)
  have hmetric := (CovariantDerivative.isMetricCompatible_leviCivitaConnection model (M := M)).mvfderiv_inner_eq
    (fun y ↦ τ.symmL ℝ y v) (ha.mdifferentiableAt (by simp)) (hb.mdifferentiableAt (by simp))
  dsimp only
  calc
    _ = mvfderiv model (fun y ↦ inner ℝ (τ.symmL ℝ y a) (τ.symmL ℝ y b)) x
        (τ.symmL ℝ x v) := fderiv_comp_inverseChart p _ hz hinner v
    _ = inner ℝ (∇ (fun y ↦ τ.symmL ℝ y a) x (τ.symmL ℝ x v)) (τ.symmL ℝ x b) +
        inner ℝ (τ.symmL ℝ x a) (∇ (fun y ↦ τ.symmL ℝ y b) x (τ.symmL ℝ x v)) := hmetric
    _ = _ := by
      rw [coordinateFrame_covariant_symm p a v hx, coordinateFrame_covariant_symm p b v hx]

end Riemannian

private lemma metricComponent_eq_frame_inner (g : SmoothMetric M) (p : M) (i j : Fin 2)
    {z : Plane} (hz : z ∈ (extChartAt model p).target) :
    letI _metricDensityDerivativeMetricG :
        RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
    let x := (extChartAt model p).symm z
    metricComponent g p i j z =
      inner ℝ (τ.symmL ℝ x (EuclideanSpace.single i 1))
        (τ.symmL ℝ x (EuclideanSpace.single j 1)) := by
  let _metricDensityDerivativeMetricG :
      RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  change g.inner ((extChartAt model p).symm z)
    (mfderiv model model (extChartAt model p).symm z
      ((NormedSpace.fromTangentSpace z).symm (EuclideanSpace.single i 1)))
    (mfderiv model model (extChartAt model p).symm z
      ((NormedSpace.fromTangentSpace z).symm (EuclideanSpace.single j 1))) = _
  rw [← coordinateFrame_eq_inverseChart p (EuclideanSpace.single i 1) hz,
    ← coordinateFrame_eq_inverseChart p (EuclideanSpace.single j 1) hz]
  rfl

private lemma metricComponent_fderiv_actual (g : SmoothMetric M) (p : M) (i j : Fin 2)
    {z : Plane} (hz : z ∈ (extChartAt model p).target) (v : Plane) :
    letI _metricDensityDerivativeMetricG :
        RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
    let x := (extChartAt model p).symm z
    let E := fun (c : Plane) (y : M) ↦ τ.symmL ℝ y c
    fderiv ℝ (metricComponent g p i j) z v =
      inner ℝ (CovariantDerivative.leviCivitaConnection model M (E v) x
        (E (EuclideanSpace.single i 1) x)) (E (EuclideanSpace.single j 1) x) +
      inner ℝ (E (EuclideanSpace.single i 1) x)
        (CovariantDerivative.leviCivitaConnection model M (E v) x
          (E (EuclideanSpace.single j 1) x)) := by
  let _metricDensityDerivativeMetricG :
      RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  have heq : metricComponent g p i j =ᶠ[𝓝 z]
      (fun w ↦ inner ℝ (τ.symmL ℝ ((extChartAt model p).symm w) (EuclideanSpace.single i 1))
        (τ.symmL ℝ ((extChartAt model p).symm w) (EuclideanSpace.single j 1))) := by
    filter_upwards [(isOpen_extChartAt_target (I := model) p).mem_nhds hz] with w hw
    exact metricComponent_eq_frame_inner g p i j hw
  dsimp only
  rw [heq.fderiv_eq]
  exact coordinateInner_fderiv p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) v hz

private lemma canonical_basisAt_apply (p : M) {x : M}
    (hx : x ∈ (extChartAt model p).source) (i : Fin 2) :
    let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
    let hxτ : x ∈ τ.baseSet := by
      simpa only [τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hx
    τ.basisAt (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis hxτ i =
      τ.symmL ℝ x (EuclideanSpace.single i 1) := by
  dsimp only
  simp only [Trivialization.basisAt, Basis.map_apply, Trivialization.linearEquivAt_symm_apply,
    OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  rw [Trivialization.symmL_apply]
  simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using hx

/-- Differentiate the actual chart density using the actual metric's LC connection. -/
public theorem fderiv_metricDensity (g : SmoothMetric M) (p : M) {z : Plane}
    (hz : z ∈ (extChartAt model p).target) (v : Plane) :
    letI _metricDensityDerivativeMetricG :
        RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
    let x := (extChartAt model p).symm z
    fderiv ℝ (metricDensity g p) z v = metricDensity g p z *
      LinearMap.trace ℝ (TangentSpace model x)
        (CovariantDerivative.leviCivitaConnection model M (fun y ↦ τ.symmL ℝ y v) x).toLinearMap := by
  classical
  let _metricDensityDerivativeMetricG :
      RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  let x := (extChartAt model p).symm z
  have hx : x ∈ (extChartAt model p).source := (extChartAt model p).map_target hz
  have hxτ : x ∈ τ.baseSet := by
    simpa only [τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hx
  let b : Basis (Fin 2) ℝ (TangentSpace model x) :=
    τ.basisAt (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis hxτ
  let L : TangentSpace model x →ₗ[ℝ] TangentSpace model x :=
    (CovariantDerivative.leviCivitaConnection model M (fun y ↦ τ.symmL ℝ y v) x).toLinearMap
  let G : Fin 2 → Fin 2 → Plane → ℝ := fun i j ↦ metricComponent g p i j
  let D : Plane → ℝ := fun w ↦ G 0 0 w * G 1 1 w - G 0 1 w * G 1 0 w
  have hb (i : Fin 2) : b i = τ.symmL ℝ x (EuclideanSpace.single i 1) :=
    canonical_basisAt_apply p hx i
  have hG (i j : Fin 2) : G i j z = inner ℝ (b i) (b j) := by
    dsimp only [G]
    rw [metricComponent_eq_frame_inner g p i j hz, hb i, hb j]
  have hDG (i j : Fin 2) : fderiv ℝ (G i j) z v =
      inner ℝ (L (b i)) (b j) + inner ℝ (b i) (L (b j)) := by
    simpa only [G, L, hb, ContinuousLinearMap.coe_coe] using
      metricComponent_fderiv_actual g p i j hz v
  have hDiff (i j : Fin 2) : DifferentiableAt ℝ (G i j) z :=
    ((metricComponent_contDiffOn g p i j).contDiffAt
      ((isOpen_extChartAt_target (I := model) p).mem_nhds hz)).differentiableAt (by simp)
  have hDdiff : DifferentiableAt ℝ D z :=
    ((hDiff 0 0).mul (hDiff 1 1)).sub ((hDiff 0 1).mul (hDiff 1 0))
  have hP : Matrix.PosDef (Matrix.of (fun i j : Fin 2 ↦ metricComponent g p i j z)) :=
    metricComponent_posDef g p hz
  have hDpos : 0 < D z := by
    have hdet : 0 < Matrix.det (Matrix.of (fun i j : Fin 2 ↦ metricComponent g p i j z)) :=
      hP.det_pos
    rw [Matrix.det_fin_two] at hdet
    exact hdet
  have hDder : fderiv ℝ D z v = 2 * D z * LinearMap.trace ℝ (TangentSpace model x) L := by
    have hd : HasFDerivAt D
        (G 0 0 z • fderiv ℝ (G 1 1) z + G 1 1 z • fderiv ℝ (G 0 0) z -
          (G 0 1 z • fderiv ℝ (G 1 0) z + G 1 0 z • fderiv ℝ (G 0 1) z)) z :=
      (((hDiff 0 0).hasFDerivAt).mul (hDiff 1 1).hasFDerivAt).sub
        (((hDiff 0 1).hasFDerivAt).mul (hDiff 1 0).hasFDerivAt)
    rw [hd.fderiv]
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
    dsimp only [D]
    rw [hDG 0 0, hDG 1 1, hDG 0 1, hDG 1 0, hG 0 0, hG 1 1, hG 0 1, hG 1 0]
    exact gramDet_trace b L
  have hrho : metricDensity g p = fun w ↦ Real.sqrt (D w) := by
    funext w
    simp only [metricDensity, D, G, Matrix.det_fin_two]
    rfl
  dsimp only
  change fderiv ℝ (metricDensity g p) z v =
    metricDensity g p z * LinearMap.trace ℝ (TangentSpace model x) L
  rw [hrho, fderiv_sqrt hDdiff hDpos.ne']
  simp only [smul_apply, smul_eq_mul]
  rw [hDder]
  let r := Real.sqrt (D z)
  have hr : r ≠ 0 := (Real.sqrt_pos.mpr hDpos).ne'
  have hsq : r ^ 2 = D z := Real.sq_sqrt hDpos.le
  change (1 / (2 * r)) * (2 * D z * LinearMap.trace ℝ (TangentSpace model x) L) =
    r * LinearMap.trace ℝ (TangentSpace model x) L
  rw [← hsq]
  field_simp [hr]


end CriticalPoint
