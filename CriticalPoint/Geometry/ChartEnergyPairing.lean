module

public import CriticalPoint.Geometry.ChartEllipticCoefficient
public import CriticalPoint.Geometry.ChartScalarLocalizationDerivative
public import CriticalPoint.Geometry.GreenIdentity
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import CriticalPoint.Geometry.Gradient
import CriticalPoint.Geometry.MetricChristoffel
import CriticalPoint.Geometry.MetricChartVolumeBochner
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Ring

/-!
# Actual surface gradient energy in native chart coordinates

The original smooth surface metric determines both its Riemannian gradient and
its chart divergence coefficient `A = metricDensity • coordinateMetricInverse`.
On the true chart target, the metric-density-weighted gradient pairing equals
the native Euclidean pairing of `A` applied to the actual Riesz gradient of the
localized first function with the localized second gradient. For smooth data on
a compact Hausdorff Borel surface, when the second function is supported in the
true chart source, the coordinate pairing is genuinely L1 and its integral is
exactly the original surface gradient-energy integral.

The pointwise proof expands vectors in the canonical coordinate frame. The
coordinate metric converts vector coordinates to metric covector pairings;
its actual inverse and metric Riesz duality recover the gradient coordinates.
The same proved Gram-to-covector identity is public for actual tensor-divergence
coordinates, without assuming that the tensor is self-adjoint.
No isometry of the chart is assumed. The native planar Riesz map then identifies
the component contraction with the actual coefficient operator pairing.

For the integral identity, the proved surface Green theorem supplies actual L1
of the smooth gradient pairing. Genuine metric-chart Bochner transport derives
coordinate L1 before comparing integrals. Outside the chart source the second
function vanishes on a neighbourhood, hence so does its actual gradient. This
reduces the full surface integral to the true chart without a boundary term.

Source role: the standard coordinate energy form of the Laplace operator, used
for the genuine weak eigenfunction equation and local elliptic regularity in
the spectral realization underlying Gu–Yau, `critical-points.pdf`, Theorem 1.2.
-/

@[expose] public section

open Bundle Set Matrix MeasureTheory Filter
open scoped Manifold ContDiff BigOperators

noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

/-- The genuine coordinate Gram matrix converts tangent coordinates to metric covector pairings. -/
theorem chartEnergy_metric_mulVec (g : SmoothMetric M) (p : M) {z : Plane}
    (hz : z ∈ (extChartAt model p).target)
    (V : TangentSpace model ((extChartAt model p).symm z)) :
    let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
    let x := (extChartAt model p).symm z
    Matrix.of (fun i j : Fin 2 ↦ metricComponent g p i j z) *ᵥ
        (fun k ↦ (τ.linearMapAt ℝ x V) k) =
      (fun l ↦ inner ℝ V (coordinateFrame p l x)) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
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

/-- The actual metric gradient pairing is the inverse metric contracted with
true chart differentials. -/
private theorem gradient_inner_chartScalarLocalization (g : SmoothMetric M) (p : M)
    {z : Plane} (hz : z ∈ (extChartAt model p).target) (u v : M → ℝ)
    (hu : MDifferentiableAt model 𝓘(ℝ, ℝ) u ((extChartAt model p).symm z))
    (hv : MDifferentiableAt model 𝓘(ℝ, ℝ) v ((extChartAt model p).symm z)) :
    let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    inner ℝ (gradient u ((extChartAt model p).symm z))
        (gradient v ((extChartAt model p).symm z)) =
      ∑ i : Fin 2, (∑ j : Fin 2, coordinateMetricInverse g p z i j *
        fderiv ℝ (chartScalarLocalization p u) z (EuclideanSpace.single j 1)) *
          fderiv ℝ (chartScalarLocalization p v) z (EuclideanSpace.single i 1) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  let x := (extChartAt model p).symm z
  have hx : x ∈ (extChartAt model p).source := (extChartAt model p).map_target hz
  have hdu (i : Fin 2) : fderiv ℝ (chartScalarLocalization p u) z
      (EuclideanSpace.single i 1) = inner ℝ (gradient u x) (coordinateFrame p i x) := by
    rw [(hasFDerivAt_chartScalarLocalization p u hz hu).fderiv]
    exact (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)
      (E := TangentSpace model x) (y := mvfderiv model u x)
      (x := coordinateFrame p i x)).symm
  have hdv (i : Fin 2) : fderiv ℝ (chartScalarLocalization p v) z
      (EuclideanSpace.single i 1) = inner ℝ (gradient v x) (coordinateFrame p i x) := by
    rw [(hasFDerivAt_chartScalarLocalization p v hz hv).fderiv]
    exact (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)
      (E := TangentSpace model x) (y := mvfderiv model v x)
      (x := coordinateFrame p i x)).symm
  have hcoord : coordinateMetricInverse g p z *ᵥ
      (fun i ↦ fderiv ℝ (chartScalarLocalization p u) z (EuclideanSpace.single i 1)) =
        fun i ↦ (τ.linearMapAt ℝ x (gradient u x)) i := by
    simp_rw [hdu]
    rw [← chartEnergy_metric_mulVec g p hz (gradient u x), Matrix.mulVec_mulVec,
      coordinateMetricInverse_mul_metric g p hz, Matrix.one_mulVec]
  dsimp only
  calc
    _ = inner ℝ (∑ i : Fin 2,
          (τ.linearMapAt ℝ x (gradient u x)) i • coordinateFrame p i x) (gradient v x) := by
      rw [coordinateFrame_sum p hx (gradient u x)]
    _ = ∑ i : Fin 2, (τ.linearMapAt ℝ x (gradient u x)) i *
          fderiv ℝ (chartScalarLocalization p v) z (EuclideanSpace.single i 1) := by
      simp only [sum_inner, real_inner_smul_left, hdv]
      apply Finset.sum_congr rfl
      intro i _
      rw [real_inner_comm (coordinateFrame p i x) (gradient v x)]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← congrFun hcoord i]
      rfl

private theorem chartEnergy_planeRiesz_apply (d : Plane →L[ℝ] ℝ) (i : Fin 2) :
    ((InnerProductSpace.toDual ℝ Plane).symm d) i = d (EuclideanSpace.single i 1) := by
  have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := Plane)
    (y := d) (x := EuclideanSpace.single i 1)
  simpa only [EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul] using h

/-- Native Euclidean vector form with the actual metric divergence coefficient. -/
theorem gradient_inner_chartEllipticCoefficient (g : SmoothMetric M) (p : M)
    {z : Plane} (hz : z ∈ (extChartAt model p).target) (u v : M → ℝ)
    (hu : MDifferentiableAt model 𝓘(ℝ, ℝ) u ((extChartAt model p).symm z))
    (hv : MDifferentiableAt model 𝓘(ℝ, ℝ) v ((extChartAt model p).symm z)) :
    let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    metricDensity g p z * inner ℝ (gradient u ((extChartAt model p).symm z))
        (gradient v ((extChartAt model p).symm z)) =
      inner ℝ (chartEllipticCoefficient g p z ((InnerProductSpace.toDual ℝ Plane).symm
          (fderiv ℝ (chartScalarLocalization p u) z)))
        ((InnerProductSpace.toDual ℝ Plane).symm
          (fderiv ℝ (chartScalarLocalization p v) z)) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  rw [gradient_inner_chartScalarLocalization g p hz u v hu hv]
  simp only [PiLp.inner_apply, Real.inner_apply, chartEllipticCoefficient_apply,
    chartEnergy_planeRiesz_apply]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem chartEnergy_gradient_eq_zero (g : SmoothMetric M) (u : M → ℝ) {x : M}
    (hx : x ∉ tsupport u) :
    let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    gradient u x = 0 := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  have heq : u =ᶠ[nhds x] (fun _ : M ↦ (0 : ℝ)) := notMem_tsupport_iff_eventuallyEq.mp hx
  have hd : mfderiv model 𝓘(ℝ, ℝ) u x = 0 := by
    have h := heq.mfderiv_eq (I := model) (I' := 𝓘(ℝ, ℝ))
    rw [mfderiv_const] at h
    simpa using h
  change (InnerProductSpace.toDual ℝ (TangentSpace model x)).symm (mvfderiv model u x) = 0
  simp only [mvfderiv, hd, ContinuousLinearMap.comp_zero, map_zero]

variable [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

/-- Genuine Bochner transport of the actual gradient-energy pairing for a
smooth second factor supported in the true chart source, including coordinate L1. -/
private theorem integral_gradient_pairing_chartScalarLocalization (g : SmoothMetric M) (p : M)
    (u v : M → ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u)
    (hv : ContMDiff model 𝓘(ℝ, ℝ) ∞ v)
    (hs : tsupport v ⊆ (extChartAt model p).source) :
    let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    let W : Plane → ℝ := fun z ↦ metricDensity g p z *
      ∑ i : Fin 2, (∑ j : Fin 2, coordinateMetricInverse g p z i j *
        fderiv ℝ (chartScalarLocalization p u) z (EuclideanSpace.single j 1)) *
          fderiv ℝ (chartScalarLocalization p v) z (EuclideanSpace.single i 1)
    IntegrableOn W (extChartAt model p).target (MeasureTheory.volume : MeasureTheory.Measure Plane) ∧
      (∫ x, inner ℝ (gradient u x) (gradient v x) ∂riemannianVolume g) =
        ∫ z in (extChartAt model p).target, W z := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let P : M → ℝ := fun x ↦ inner ℝ (gradient u x) (gradient v x)
  have hPs : ContMDiff model 𝓘(ℝ, ℝ) ∞ P :=
    (gradient_contMDiff u hu).inner_bundle (gradient_contMDiff v hv)
  have hPi : MeasureTheory.Integrable P (riemannianVolume g) :=
    (integral_gradient_pairing_eq_neg_laplacian g u v hu hv).1
  have hvol : (riemannianVolume g).restrict (extChartAt model p).source =
      metricChartVolume g p :=
    (Classical.choose_spec (existsUnique_riemannianVolume g).exists) p
  have hPc : MeasureTheory.Integrable P (metricChartVolume g p) := by
    rw [← hvol]
    exact hPi.restrict
  obtain ⟨hWi, hWeq⟩ := integral_metricChartVolume g p P hPs.continuous.measurable hPc
  have htarget := (isOpen_extChartAt_target (I := model) p).measurableSet
  have hformula : (fun z ↦ metricDensity g p z * P ((extChartAt model p).symm z)) =ᵐ[
      (MeasureTheory.volume : MeasureTheory.Measure Plane).restrict (extChartAt model p).target]
      fun z ↦ metricDensity g p z *
        ∑ i : Fin 2, (∑ j : Fin 2, coordinateMetricInverse g p z i j *
          fderiv ℝ (chartScalarLocalization p u) z (EuclideanSpace.single j 1)) *
            fderiv ℝ (chartScalarLocalization p v) z (EuclideanSpace.single i 1) := by
    filter_upwards [MeasureTheory.ae_restrict_mem htarget] with z hz
    congr 1
    exact gradient_inner_chartScalarLocalization g p hz u v
      (hu.mdifferentiableAt (by simp)) (hv.mdifferentiableAt (by simp))
  dsimp only
  refine ⟨hWi.congr hformula, ?_⟩
  calc
    _ = ∫ x, P x ∂metricChartVolume g p := by
      rw [← hvol]
      symm
      apply MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hxs : x ∉ tsupport v := fun hxv ↦ hx (hs hxv)
      dsimp only [P]
      rw [chartEnergy_gradient_eq_zero g v hxs, inner_zero_right]
    _ = _ := hWeq.trans (MeasureTheory.integral_congr_ae hformula)

/-- The exact actual surface gradient-energy integral is the native planar
divergence-coefficient pairing, with coordinate integrability established. -/
theorem integral_gradient_pairing_chartEllipticCoefficient (g : SmoothMetric M) (p : M)
    (u v : M → ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u)
    (hv : ContMDiff model 𝓘(ℝ, ℝ) ∞ v)
    (hs : tsupport v ⊆ (extChartAt model p).source) :
    let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    let W : Plane → ℝ := fun z ↦
      inner ℝ (chartEllipticCoefficient g p z ((InnerProductSpace.toDual ℝ Plane).symm
          (fderiv ℝ (chartScalarLocalization p u) z)))
        ((InnerProductSpace.toDual ℝ Plane).symm
          (fderiv ℝ (chartScalarLocalization p v) z))
    IntegrableOn W (extChartAt model p).target (volume : Measure Plane) ∧
      (∫ x, inner ℝ (gradient u x) (gradient v x) ∂riemannianVolume g) =
        ∫ z in (extChartAt model p).target, W z := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  have heq : (fun z : Plane ↦ metricDensity g p z *
        ∑ i : Fin 2, (∑ j : Fin 2, coordinateMetricInverse g p z i j *
          fderiv ℝ (chartScalarLocalization p u) z (EuclideanSpace.single j 1)) *
            fderiv ℝ (chartScalarLocalization p v) z (EuclideanSpace.single i 1)) =
      fun z ↦ inner ℝ (chartEllipticCoefficient g p z ((InnerProductSpace.toDual ℝ Plane).symm
          (fderiv ℝ (chartScalarLocalization p u) z)))
        ((InnerProductSpace.toDual ℝ Plane).symm
          (fderiv ℝ (chartScalarLocalization p v) z)) := by
    funext z
    simp only [PiLp.inner_apply, Real.inner_apply, chartEllipticCoefficient_apply,
      chartEnergy_planeRiesz_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have h := integral_gradient_pairing_chartScalarLocalization g p u v hu hv hs
  dsimp only at h ⊢
  rwa [heq] at h

end CriticalPoint
