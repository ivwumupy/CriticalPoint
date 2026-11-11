module

public import CriticalPoint.Asymptotics.SingularTensorCorrection
public import CriticalPoint.Geometry.FiniteCriticalAuxiliaryChartError
public import CriticalPoint.Analysis.MeasurableTensorChartBound
public import CriticalPoint.Geometry.WeakEndomorphismDivergenceChart
public import CriticalPoint.Geometry.KillingFromCoordinateProjection
import CriticalPoint.Geometry.ChartScalarLocalizationDerivative
import CriticalPoint.Geometry.ChartEnergyPairing
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# Weighted auxiliary chart tests with a finite critical set

An explicit Lorentzian energy bound yields the genuine canonical weak tests
of the original weighted auxiliary tensor. Finite singularities are removed
using its intrinsic L2 norm, while the coordinate source is identified almost
everywhere off the finite critical set. Neither Morse critical points nor a
regular zero value is required.
-/

@[expose] public section
open Bundle Filter MeasureTheory Set Matrix
open scoped Manifold ContDiff Topology ENNReal
noncomputable section
namespace CriticalPoint
namespace FiniteCriticalWeightedAuxiliaryChartTests

local instance finiteCriticalChartEndNormed : NormedAddCommGroup (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance finiteCriticalChartEndSpace : NormedSpace ℝ (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M]

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem gradient_coordinate_formula (g : SmoothMetric M) (p : M)
    (u : M → ℝ) {z : Plane} (hz : z ∈ (extChartAt model p).target)
    (hu : MDifferentiableAt model 𝓘(ℝ, ℝ) u ((extChartAt model p).symm z)) :
    let _weightedChartMetricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
    τ.continuousLinearMapAt ℝ ((extChartAt model p).symm z)
        (gradient u ((extChartAt model p).symm z)) =
      canonicalMetricGradient g p z (fderiv ℝ (chartScalarLocalization p u) z) := by
  let _weightedChartMetricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  let x := (extChartAt model p).symm z
  let D := fderiv ℝ (chartScalarLocalization p u) z
  have hd (j : Fin 2) : D (EuclideanSpace.single j 1) =
      inner ℝ (gradient u x) (coordinateFrame p j x) := by
    rw [show D = (mvfderiv model u x).comp (τ.symmL ℝ x) from
      (hasFDerivAt_chartScalarLocalization p u hz hu).fderiv]
    exact (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)
      (E := TangentSpace model x) (y := mvfderiv model u x)
      (x := coordinateFrame p j x)).symm
  have hraise : coordinateMetricInverse g p z *ᵥ (fun j ↦ D (EuclideanSpace.single j 1)) =
      fun i ↦ (τ.continuousLinearMapAt ℝ x (gradient u x)) i := by
    simp_rw [hd]
    rw [← chartEnergy_metric_mulVec g p hz (gradient u x), Matrix.mulVec_mulVec,
      coordinateMetricInverse_mul_metric g p hz, Matrix.one_mulVec]
    rfl
  dsimp only
  rw [canonicalMetricGradient]
  have hrepr := (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr
    (τ.continuousLinearMapAt ℝ x (gradient u x))
  simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, ← hraise,
    Matrix.mulVec, dotProduct, D] using hrepr.symm

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem cutoff_gradient_coordinates (g : SmoothMetric M) (p : M)
    (χ v : M → ℝ)
    (Ω : TopologicalSpace.Opens Plane)
    (hΩ : (Ω : Set Plane) ⊆ (extChartAt model p).target)
    (hχone : ∀ z ∈ Ω, χ ((extChartAt model p).symm z) = 1)
    {z : Plane} (hz : z ∈ Ω)
    (hv : MDifferentiableAt model 𝓘(ℝ, ℝ) v ((extChartAt model p).symm z)) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    let W := chartScalarLocalization p (fun x ↦ χ x * v x)
    W z = v ((extChartAt model p).symm z) ∧
    canonicalMetricGradient g p z (fderiv ℝ W z) =
      (trivializationAt Plane (TangentSpace model : M → Type _) p).continuousLinearMapAt ℝ
        ((extChartAt model p).symm z) (gradient v ((extChartAt model p).symm z)) := by
  let _weightedChartMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hval (w : Plane) (hw : w ∈ (extChartAt model p).target) (a : M → ℝ) :
      chartScalarLocalization p a w = a ((extChartAt model p).symm w) := by
    dsimp only [chartScalarLocalization]
    exact Subtype.val_injective.extend_apply _ _ ⟨w, hw⟩
  have hlocal : chartScalarLocalization p (fun x ↦ χ x * v x) =ᶠ[𝓝 z]
      chartScalarLocalization p v := by
    filter_upwards [Ω.isOpen.mem_nhds hz] with w hw
    rw [hval w (hΩ hw), hval w (hΩ hw), hχone w hw, one_mul]
  refine ⟨?_, ?_⟩
  · rw [hval z (hΩ hz), hχone z hz, one_mul]
  · rw [hlocal.fderiv_eq]
    exact (gradient_coordinate_formula g p v (hΩ hz)
      hv).symm

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem ae_noncritical (g : SmoothMetric M) (p : M) (u : M → ℝ)
    (s : Set Plane) (hsm : MeasurableSet s) (hs : s ⊆ (extChartAt model p).target) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    (criticalSet u).Finite →
      ∀ᵐ z ∂volume.restrict s, (extChartAt model p).symm z ∉ criticalSet u := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro hu
  have hbad : (s ∩ (extChartAt model p).symm ⁻¹' criticalSet u).Countable := by
    apply (hu.image (extChartAt model p)).countable.mono
    intro z hz
    exact ⟨(extChartAt model p).symm z, hz.2, (extChartAt model p).right_inv (hs hz.1)⟩
  have hz : volume (s ∩ (extChartAt model p).symm ⁻¹' criticalSet u) = 0 :=
    hbad.measure_zero volume
  apply (ae_restrict_iff' hsm).2
  have hn : ∀ᵐ z ∂(volume : Measure Plane), z ∉ s ∩ (extChartAt model p).symm ⁻¹' criticalSet u :=
    measure_eq_zero_iff_ae_notMem.mp hz
  filter_upwards [hn] with z hz hzs
  exact fun hc ↦ hz ⟨hzs, hc⟩

private theorem finite_critical_chart_tests (g : SmoothMetric M) (p : M)
    (Ω : TopologicalSpace.Opens Plane) (hK : IsCompact (closure (Ω : Set Plane)))
    (hU : closure (Ω : Set Plane) ⊆ (extChartAt model p).target) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∀ (u : M → ℝ) (lam : ℝ), IsEigenfunction u lam → 0 < lam → (criticalSet u).Finite →
    MemLp (tracefreeFieldMassNorm g (weightedAuxiliaryTensor u lam)) 2 (riemannianVolume g) →
    MemLp (fun x ↦ ‖auxiliaryDivergenceMain u lam x‖) 2 (riemannianVolume g) →
    Integrable (fun x ↦ ‖auxiliaryDivergenceError u lam x‖) (riemannianVolume g) →
    CanonicalWeakDivergenceTests g p Ω (endomorphismCoordinate p (weightedAuxiliaryTensor u lam))
      (fun z ↦ (trivializationAt Plane (TangentSpace model : M → Type _) p).continuousLinearMapAt ℝ
        ((extChartAt model p).symm z)
        (auxiliaryDivergenceMain u lam ((extChartAt model p).symm z) +
          auxiliaryDivergenceError u lam ((extChartAt model p).symm z))) := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro u lam hu hlam hS hA hG hr
  have hΩ : (Ω : Set Plane) ⊆ (extChartAt model p).target := subset_closure.trans hU
  have hweak := hasWeakEndomorphismDivergence_weightedAuxiliaryTensor_of_finite_criticalSet
    g u lam hu hlam hS hA hG hr
  have hmeas := (sectionChartMeasurable_auxiliary_fields_of_finite_criticalSet u lam hu.1 hlam hS).1
  obtain ⟨C, _, hchart⟩ := exists_measurable_tensor_patch_lp_bound g p (Ω : Set Plane)
    Ω.isOpen.measurableSet hK hU 2 (by norm_num) (by norm_num)
  obtain ⟨_hm, hb⟩ := hchart (weightedAuxiliaryTensor u lam) hmeas hA.aestronglyMeasurable
  have hloc2 : MemLp (endomorphismCoordinate p (weightedAuxiliaryTensor u lam)) 2
      (volume.restrict (Ω : Set Plane)) := hb.trans_lt (by finiteness)
  have hfinite : volume (Ω : Set Plane) < ⊤ :=
    (measure_mono subset_closure).trans_lt hK.measure_lt_top
  let _finitePatch : IsFiniteMeasure (volume.restrict (Ω : Set Plane)) := isFiniteMeasure_restrict.mpr hfinite.ne
  have hloc1 : IntegrableOn (endomorphismCoordinate p (weightedAuxiliaryTensor u lam))
      (Ω : Set Plane) volume := hloc2.integrable (by norm_num)
  have hloc : LocallyIntegrableOn (endomorphismCoordinate p (weightedAuxiliaryTensor u lam))
      (Ω : Set Plane) volume := hloc1.locallyIntegrableOn
  apply chart_weak_divergence_of_surface_weak_divergence g p hΩ
    (weightedAuxiliaryTensor u lam)
    (fun x ↦ auxiliaryDivergenceMain u lam x + auxiliaryDivergenceError u lam x) hloc
  intro X hX _
  obtain ⟨ht, hd, he⟩ := hweak X hX
  exact ⟨hd, ht, by linarith⟩

end FiniteCriticalWeightedAuxiliaryChartTests

open FiniteCriticalWeightedAuxiliaryChartTests

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M]

/-- Finite critical sets and Lorentzian control give the original weighted tensor
its genuine cutoff chart tests and a uniform local L1 remainder bound. -/
public theorem exists_weightedAuxiliary_chart_tests_of_lorentzian_estimate (g : SmoothMetric M)
    (Dmax : ℝ) (hD : 0 ≤ Dmax) :
  letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  ∀ (p : M) (χ : M → ℝ), ContMDiff model 𝓘(ℝ, ℝ) ∞ χ →
    tsupport χ ⊆ (extChartAt model p).source →
  ∀ Ω : TopologicalSpace.Opens Plane, IsCompact (closure (Ω : Set Plane)) →
    closure (Ω : Set Plane) ⊆ (extChartAt model p).target →
    (∀ z ∈ Ω, χ ((extChartAt model p).symm z) = 1) →
  ∃ L : ℝ, 0 ≤ L ∧ ∀ (u : M → ℝ) (lam : ℝ),
    1 ≤ lam → IsEigenfunction u lam → (criticalSet u).Finite →
  let Q : M → ℝ := fun x ↦ weightedLogEnergyGradient u lam x ^ 2 /
    (1 + Real.log (energy lam (u x) (gradient u x)) ^ 2)
  Integrable Q (riemannianVolume g) → (∫ x, Q x ∂riemannianVolume g) ≤ Dmax →
  let W := chartScalarLocalization p (fun x ↦ χ x * Real.log (energy lam (u x) (gradient u x)))
  let Z := fun z ↦ canonicalMetricGradient g p z (fderiv ℝ W z)
  let R := fun z ↦ (trivializationAt Plane (TangentSpace model : M → Type _) p).continuousLinearMapAt ℝ
    ((extChartAt model p).symm z) (auxiliaryDivergenceError u lam ((extChartAt model p).symm z))
  MemLp R 1 (volume.restrict (Ω : Set Plane)) ∧
    eLpNorm R 1 (volume.restrict (Ω : Set Plane)) ≤ ENNReal.ofReal (L / Real.sqrt lam) ∧
    CanonicalWeakDivergenceTests g p Ω
      (endomorphismCoordinate p (weightedAuxiliaryTensor u lam))
      (fun z ↦ (deriv auxiliaryTensorWeight (W z) - auxiliaryTensorWeight (W z)) •
        endomorphismCoordinate p (gradientProjection u) z (Z z) -
        (deriv auxiliaryTensorWeight (W z) / 2) • Z z + R z) := by
  let _weightedChartMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro p χ hχ hsource Ω hK hU hone
  obtain ⟨L, hL, herror⟩ := exists_auxiliary_error_coordinate_bound_of_lorentzian_estimate g Dmax hD p χ hχ hsource Ω hK hU hone
  refine ⟨L, hL, ?_⟩
  intro u lam hlam hu hS
  dsimp only
  intro hQ hQD
  obtain ⟨hR, hRbound⟩ := herror u lam hlam hu hS hQ hQD
  refine ⟨hR, hRbound, ?_⟩
  let v : M → ℝ := fun x ↦ Real.log (energy lam (u x) (gradient u x))
  let W := chartScalarLocalization p (fun x ↦ χ x * v x)
  let Z := fun z ↦ canonicalMetricGradient g p z (fderiv ℝ W z)
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  let R := fun z ↦ τ.continuousLinearMapAt ℝ ((extChartAt model p).symm z)
    (auxiliaryDivergenceError u lam ((extChartAt model p).symm z))
  let D := fun z ↦ (deriv auxiliaryTensorWeight (W z) - auxiliaryTensorWeight (W z)) •
    endomorphismCoordinate p (gradientProjection u) z (Z z) -
    (deriv auxiliaryTensorWeight (W z) / 2) • Z z + R z
  let D₀ := fun z ↦ τ.continuousLinearMapAt ℝ ((extChartAt model p).symm z)
    (auxiliaryDivergenceMain u lam ((extChartAt model p).symm z) +
      auxiliaryDivergenceError u lam ((extChartAt model p).symm z))
  change CanonicalWeakDivergenceTests g p Ω
    (endomorphismCoordinate p (weightedAuxiliaryTensor u lam)) D
  have hΩ : (Ω : Set Plane) ⊆ (extChartAt model p).target := subset_closure.trans hU
  have hpos : 0 < lam := zero_lt_one.trans_le hlam
  obtain ⟨_, _, hglobal⟩ := weightedAuxiliaryTensor_bounds_of_lorentzian_estimate g Dmax hD
  obtain ⟨hLA, hLG, hr, _⟩ := hglobal u lam hu hlam hS hQ hQD (tracefreeBasis g)
  have hweak := finite_critical_chart_tests g p Ω hK hU u lam hu hpos hS hLA hLG hr
  have hDeq (z : Plane) (hz : z ∈ Ω)
      (hn : (extChartAt model p).symm z ∉ criticalSet u) : D₀ z = D z := by
    have hE : 0 < energy lam (u ((extChartAt model p).symm z))
        (gradient u ((extChartAt model p).symm z)) := by
      apply (energy_pos_iff hpos).mpr
      left
      exact fun h ↦ hn ((gradient_eq_zero_iff u _).mp h)
    have hv : ContMDiffAt model 𝓘(ℝ, ℝ) ∞ v ((extChartAt model p).symm z) :=
      ((Real.contDiffAt_log).mpr hE.ne').contMDiffAt.comp ((extChartAt model p).symm z)
        (energy_contMDiff u hu.1 lam ((extChartAt model p).symm z))
    have hloc := cutoff_gradient_coordinates g p χ v Ω hΩ hone hz
      (hv.mdifferentiableAt (by simp))
    have hx : (extChartAt model p).symm z ∈ τ.baseSet := by
      simpa only [τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
        (extChartAt model p).map_target (hΩ hz)
    have hconj (w : TangentSpace model ((extChartAt model p).symm z)) :
        τ.continuousLinearMapAt ℝ ((extChartAt model p).symm z)
          (gradientProjection u ((extChartAt model p).symm z) w) =
        endomorphismCoordinate p (gradientProjection u) z
          (τ.continuousLinearMapAt ℝ ((extChartAt model p).symm z) w) := by
      change _ = τ.continuousLinearMapAt ℝ ((extChartAt model p).symm z)
        (gradientProjection u ((extChartAt model p).symm z)
          (τ.symmL ℝ ((extChartAt model p).symm z)
            (τ.continuousLinearMapAt ℝ ((extChartAt model p).symm z) w)))
      rw [τ.symmL_continuousLinearMapAt hx]
    dsimp only [D₀, D, Z, W]
    rw [hloc.1, hloc.2, map_add]
    simp only [auxiliaryDivergenceMain, map_sub, map_smul, hconj]
    rfl
  intro l ψ
  obtain ⟨h₁, h₂, h₃, heq⟩ := hweak l ψ
  have heqtest :
      (fun z ↦ metricDensity g p z *
        (∑ k : Fin 2, metricComponent g p l k z * (D₀ z) k) * ψ z) =ᵐ[
          volume.restrict (Ω : Set Plane)]
      (fun z ↦ metricDensity g p z *
        (∑ k : Fin 2, metricComponent g p l k z * (D z) k) * ψ z) := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet,
      ae_noncritical g p u (Ω : Set Plane) Ω.isOpen.measurableSet hΩ hS] with z hz hn
    rw [hDeq z hz hn]
  exact ⟨h₁.congr heqtest, h₂, h₃, (integral_congr_ae heqtest).symm.trans heq⟩

end CriticalPoint
