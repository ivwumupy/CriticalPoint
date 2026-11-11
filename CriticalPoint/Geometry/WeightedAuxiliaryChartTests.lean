module

public import CriticalPoint.Geometry.WeightedAuxiliaryTensorEstimates
import CriticalPoint.Spectral.WeightedAuxiliaryVariationalSolution
public import CriticalPoint.Geometry.WeakEndomorphismDivergenceChart
import CriticalPoint.Geometry.EndomorphismProductDivergence
import CriticalPoint.Geometry.RiemannianDivergence
import CriticalPoint.Geometry.TracefreeCoercivity
public import CriticalPoint.Geometry.KillingFromCoordinateProjection
public import CriticalPoint.Geometry.ChartScalarLocalizationDerivative
import CriticalPoint.Geometry.ChartEnergyPairing
import CriticalPoint.Geometry.SurfaceCutoffLocalizationLp
import CriticalPoint.Geometry.GaussianCurvatureSmoothness
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Original weighted auxiliary tensor tests in an actual surface chart

For the original smooth metric on a compact Hausdorff smooth Borel surface,
fix a critical-point bound, an actual chart, and a smooth supported cutoff
which equals one on a relatively compact open chart patch. One nonnegative
constant bounds the coordinate L1 norm of the literal auxiliary divergence
error by L/sqrt(lam), uniformly over the original Morse eigenfunctions with
regular zero, eigenvalue at least one, and the fixed critical-point bound.
The raw weighted auxiliary tensor satisfies `CanonicalWeakDivergenceTests`
with the source in equation (3.2), written using the literal cutoff localization
of log E, its differential raised by the actual inverse metric, and the raw
coordinates of the original gradient projection and error. The test predicate
retains all three integrability guards, the true metric density, and the
Levi-Civita connection of the same metric instance.

The smooth original tensor satisfies the native weak equation by the connection
trace product rule and the Riemannian divergence theorem. The proved surface
to chart transfer gives genuine coordinate tests. Equality of the cutoff to
one on the open patch identifies the localized scalar and its derivative;
the metric Gram identity identifies its raised differential with the actual
gradient coordinates. Substitution of the proved global divergence decomposition
then gives the requested source.

The error is smooth away from the finite critical set. Its intrinsic norm and
its chart coordinates are measurable, including at those critical points,
by countable-modification measurability and injectivity of the inverse chart.
Compact actual metric quadratic bounds control the forward tangent chart map.
The scalar cutoff L1 comparison transports the intrinsic error norm through
the true volume density, and the uniform original-volume bound supplies the
L/sqrt(lam) estimate. No normalization or limit input is needed.

Source: Gu--Yau, `critical-points.pdf`, Proposition 3.5 and equation (3.2), p.10;
these are the finite-stage identities used in Proposition 4.4, p.14.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Bundle Filter MeasureTheory Set Matrix
open scoped Manifold ContDiff Topology ENNReal
noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M]

private theorem smooth_surface_weak_identity (g : SmoothMetric M)
    (U : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (hU : ContMDiff model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun x ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun y : M ↦ TangentSpace model y →L[ℝ] TangentSpace model y) x (U x))) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∀ X : ∀ x : M, TangentSpace model x,
      ContMDiff model model.tangent ∞ (fun x ↦ (X x : TangentBundle model M)) →
      Integrable (fun x ↦ inner ℝ (endomorphismDivergence U x) (X x)) (riemannianVolume g) ∧
      Integrable (fun x ↦ LinearMap.trace ℝ (TangentSpace model x)
        ((U x).comp (CovariantDerivative.leviCivitaConnection model M X x)).toLinearMap)
          (riemannianVolume g) ∧
      (∫ x, inner ℝ (endomorphismDivergence U x) (X x) ∂riemannianVolume g) =
        -(∫ x, LinearMap.trace ℝ (TangentSpace model x)
          ((U x).comp (CovariantDerivative.leviCivitaConnection model M X x)).toLinearMap
            ∂riemannianVolume g) := by
  let _weightedChartMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro X hX
  let d := fun x ↦ inner ℝ (endomorphismDivergence U x) (X x)
  let t := fun x ↦ LinearMap.trace ℝ (TangentSpace model x)
    ((U x).comp (CovariantDerivative.leviCivitaConnection model M X x)).toLinearMap
  let h := fun x ↦ LinearMap.trace ℝ (TangentSpace model x)
    (CovariantDerivative.leviCivitaConnection model M (fun y ↦ U y (X y)) x).toLinearMap
  have hd : Integrable d (riemannianVolume g) :=
    (show ContMDiff model 𝓘(ℝ, ℝ) ∞ d from fun x ↦
      (endomorphismDivergence_contMDiffAt U (hU x)).inner_bundle (hX x)).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hh := integral_trace_leviCivita_eq_zero g (fun x ↦ U x (X x))
    (hU.clm_bundle_apply hX)
  change Integrable h (riemannianVolume g) ∧ (∫ x, h x ∂riemannianVolume g) = 0 at hh
  have hp (x : M) : h x = d x + t x :=
    trace_leviCivita_endomorphism_apply U X ((hU x).mdifferentiableAt (by simp))
      ((hX x).mdifferentiableAt (by simp))
  have ht : Integrable t (riemannianVolume g) := (hh.1.sub hd).congr
    (Eventually.of_forall fun x ↦ by dsimp only [Pi.sub_apply]; linarith [hp x])
  refine ⟨hd, ht, ?_⟩
  have heq : (∫ x, h x ∂riemannianVolume g) =
      (∫ x, d x ∂riemannianVolume g) + (∫ x, t x ∂riemannianVolume g) := by
    rw [← integral_add hd ht]
    exact integral_congr_ae (Eventually.of_forall hp)
  change (∫ x, d x ∂riemannianVolume g) = -(∫ x, t x ∂riemannianVolume g)
  linarith [hh.2]

/-- Weak chart tests for the smooth original weighted tensor and its literal
divergence, before substituting the cutoff source formula. -/
private theorem original_chart_tests (g : SmoothMetric M) (p : M)
    (Ω : TopologicalSpace.Opens Plane) (hΩ : (Ω : Set Plane) ⊆ (extChartAt model p).target) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∀ (u : M → ℝ) (lam : ℝ), IsEigenfunction u lam → 0 < lam → ZeroIsRegular u →
    CanonicalWeakDivergenceTests g p Ω (endomorphismCoordinate p (weightedAuxiliaryTensor u lam))
      (fun z ↦ (trivializationAt Plane (TangentSpace model : M → Type _) p).continuousLinearMapAt ℝ
        ((extChartAt model p).symm z)
        (endomorphismDivergence (weightedAuxiliaryTensor u lam) ((extChartAt model p).symm z))) := by
  let _weightedChartMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro u lam hu hlam hreg
  let A := weightedAuxiliaryTracefree g u lam hu hlam hreg
  have heq : (fun x ↦ A.1 x) = weightedAuxiliaryTensor u lam :=
    funext (weightedAuxiliaryTracefree_apply g u lam hu hlam hreg)
  have hA : ContMDiff model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun x ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun y : M ↦ TangentSpace model y →L[ℝ] TangentSpace model y) x
        (weightedAuxiliaryTensor u lam x)) := by
    rw [← heq]
    exact A.1.contMDiff
  have hloc : LocallyIntegrableOn (endomorphismCoordinate p (weightedAuxiliaryTensor u lam))
      (Ω : Set Plane) volume :=
    ((endomorphismCoordinate_contDiffOn p _ hA).continuousOn.mono hΩ).locallyIntegrableOn
      Ω.isOpen.measurableSet
  exact chart_weak_divergence_of_surface_weak_divergence g p hΩ _ _ hloc
    (fun X hX _ ↦ smooth_surface_weak_identity g _ hA X hX)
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
    (χ v : M → ℝ) (hv : ContMDiff model 𝓘(ℝ, ℝ) ∞ v)
    (Ω : TopologicalSpace.Opens Plane)
    (hΩ : (Ω : Set Plane) ⊆ (extChartAt model p).target)
    (hχone : ∀ z ∈ Ω, χ ((extChartAt model p).symm z) = 1)
    {z : Plane} (hz : z ∈ Ω) :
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
      ((hv _).mdifferentiableAt (by simp))).symm
omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem error_smooth_off_critical (g : SmoothMetric M) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∀ (u : M → ℝ) (lam : ℝ), ContMDiff model 𝓘(ℝ, ℝ) ∞ u →
    0 < lam → ZeroIsRegular u → ∀ x ∉ criticalSet u,
    ContMDiffAt model model.tangent ∞
      (fun y ↦ (auxiliaryDivergenceError u lam y : TangentBundle model M)) x := by
  let _weightedChartMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro u lam hu hlam hreg x hx
  let v : M → ℝ := fun y ↦ Real.log (energy lam (u y) (gradient u y))
  have hv := log_energy_contMDiff u hu hlam hreg
  have hV := gradient_contMDiff v hv x
  have hw : ContDiff ℝ ∞ auxiliaryTensorWeight :=
    (contDiff_const.add (contDiff_id.pow 2)).inv (fun s ↦ by positivity)
  have hf := hw.contDiffAt.contMDiffAt.comp x (hv x)
  have hdf := (contDiff_infty_iff_deriv.mp hw).2.contDiffAt.contMDiffAt.comp x (hv x)
  have hQ := gradientProjection_contMDiffAt u hu hx
  have hP := auxiliaryTensor_contMDiffAt u lam hu (energy_pos_on_surface hlam hreg x).ne'
  exact ((hdf.sub hf).smul_section ((hP.sub_section hQ).clm_bundle_apply hV)).sub_section
    (((((gaussianCurvature_contMDiff x).mul hf).mul (hu x)).div₀
      (energy_contMDiff u hu lam x) (energy_pos_on_surface hlam hreg x).ne').smul_section
        (gradient_contMDiff u hu x))

omit [CompactSpace M] in
private theorem error_measurable (g : SmoothMetric M) (p : M) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∀ (u : M → ℝ) (lam : ℝ), ContMDiff model 𝓘(ℝ, ℝ) ∞ u →
    0 < lam → ZeroIsRegular u → (criticalSet u).Finite →
    Measurable (fun x ↦ ‖auxiliaryDivergenceError u lam x‖) ∧
    Measurable (fun z : (extChartAt model p).target ↦
      (trivializationAt Plane (TangentSpace model : M → Type _) p).continuousLinearMapAt ℝ
        ((extChartAt model p).symm z) (auxiliaryDivergenceError u lam ((extChartAt model p).symm z))) := by
  let _weightedChartMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro u lam hu hlam hreg hcritical
  have hs := error_smooth_off_critical g u lam hu hlam hreg
  constructor
  · apply ContinuousOn.measurable_of_countable_compl (s := (criticalSet u)ᶜ) _
      (by simpa only [compl_compl] using hcritical.countable)
    intro x hx
    have h := ((hs x hx).inner_bundle (hs x hx)).continuousAt.sqrt
    simpa only [← norm_eq_sqrt_real_inner] using h.continuousWithinAt
  · let U := (extChartAt model p).target
    let bad : Set U := {z | (extChartAt model p).symm z ∈ criticalSet u}
    have hi : Function.Injective (fun z : U ↦ (extChartAt model p).symm z) := by
      intro z w hzw
      apply Subtype.ext
      simpa only [(extChartAt model p).right_inv z.property,
        (extChartAt model p).right_inv w.property] using congrArg (extChartAt model p) hzw
    have hbad : bad.Countable := hcritical.countable.preimage hi
    apply ContinuousOn.measurable_of_countable_compl (s := badᶜ) _
      (by simpa only [compl_compl] using hbad)
    intro z hz
    let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
    have hx : (extChartAt model p).symm z ∈ τ.baseSet := by
      simpa only [τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
        (extChartAt model p).map_target z.property
    have hc := (τ.contMDiffAt_section_iff (IB := model) (n := ∞) hx).mp (hs _ hz)
    have hsym := (contMDiffOn_extChartAt_symm (n := ∞) p (z : Plane) z.property).contMDiffAt
      ((isOpen_extChartAt_target (I := model) p).mem_nhds z.property)
    have hcont := (((hc.comp (z : Plane) hsym).continuousAt).comp
      continuous_subtype_val.continuousAt).continuousWithinAt (s := badᶜ)
    apply hcont.congr
    · intro w _
      have hw : (extChartAt model p).symm w ∈ τ.baseSet := by
        simpa only [τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
          (extChartAt model p).map_target w.property
      exact τ.continuousLinearMapAt_apply_of_mem ℝ hw _
    · exact τ.continuousLinearMapAt_apply_of_mem ℝ hx _
omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem exists_error_frame_bound (g : SmoothMetric M) (p : M)
    (K : Set Plane) (hK : IsCompact K) (hU : K ⊆ (extChartAt model p).target) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ K, ∀ v : TangentSpace model ((extChartAt model p).symm z),
      ‖(trivializationAt Plane (TangentSpace model : M → Type _) p).continuousLinearMapAt ℝ
        ((extChartAt model p).symm z) v‖ ≤ B * ‖v‖ := by
  let _weightedChartMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨c, C, hc, _, hquad⟩ := exists_metricChart_uniformBounds g p K hK hU
  refine ⟨Real.sqrt c⁻¹, Real.sqrt_nonneg _, ?_⟩
  intro z hz v
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  have hx : (extChartAt model p).symm z ∈ τ.baseSet := by
    simpa only [τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt model p).map_target (hU hz)
  have h := (hquad z hz).2.2 (τ.continuousLinearMapAt ℝ ((extChartAt model p).symm z) v)
  change c * ‖τ.continuousLinearMapAt ℝ ((extChartAt model p).symm z) v‖ ^ 2 ≤
    inner ℝ (τ.symmL ℝ ((extChartAt model p).symm z)
      (τ.continuousLinearMapAt ℝ ((extChartAt model p).symm z) v))
      (τ.symmL ℝ ((extChartAt model p).symm z)
      (τ.continuousLinearMapAt ℝ ((extChartAt model p).symm z) v)) ∧ _ at h
  rw [τ.symmL_continuousLinearMapAt hx, real_inner_self_eq_norm_sq] at h
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr hc.le)]
  have hh := mul_le_mul_of_nonneg_left h.1 (inv_nonneg.mpr hc.le)
  simpa only [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] using hh

private theorem error_coordinate_bound (g : SmoothMetric M) (N : ℕ) (p : M)
    (χ : M → ℝ) (hχ : ContMDiff model 𝓘(ℝ, ℝ) ∞ χ)
    (hsource : tsupport χ ⊆ (extChartAt model p).source)
    (Ω : TopologicalSpace.Opens Plane) (hK : IsCompact (closure (Ω : Set Plane)))
    (hU : closure (Ω : Set Plane) ⊆ (extChartAt model p).target)
    (hone : ∀ z ∈ Ω, χ ((extChartAt model p).symm z) = 1) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (u : M → ℝ) (lam : ℝ),
      1 ≤ lam → IsEigenfunction u lam → IsMorse u → ZeroIsRegular u →
      (criticalSet u).encard ≤ N →
      let R := fun z ↦ (trivializationAt Plane (TangentSpace model : M → Type _) p).continuousLinearMapAt ℝ
        ((extChartAt model p).symm z) (auxiliaryDivergenceError u lam ((extChartAt model p).symm z))
      MemLp R 1 (volume.restrict (Ω : Set Plane)) ∧
      eLpNorm R 1 (volume.restrict (Ω : Set Plane)) ≤ ENNReal.ofReal (L / Real.sqrt lam) := by
  let _weightedChartMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨B, hB, hframe⟩ := exists_error_frame_bound g p _ hK hU
  obtain ⟨C, hC, hscalar, _⟩ := exists_surface_cutoff_localization_lp_bounds g p χ hχ
    hsource 1 le_rfl (by norm_num)
  obtain ⟨D, hD, hglobal⟩ := exists_uniform_weightedAuxiliaryTensor_bounds g N
  refine ⟨B * C * D, mul_nonneg (mul_nonneg hB hC.le) hD.le, ?_⟩
  intro u lam hlam hu hm hreg hN
  let r := fun x ↦ ‖auxiliaryDivergenceError u lam x‖
  let R := fun z ↦ (trivializationAt Plane (TangentSpace model : M → Type _) p).continuousLinearMapAt ℝ
    ((extChartAt model p).symm z) (auxiliaryDivergenceError u lam ((extChartAt model p).symm z))
  let F := chartScalarLocalization p (fun x ↦ χ x * r x)
  have hΩ : (Ω : Set Plane) ⊆ (extChartAt model p).target := subset_closure.trans hU
  obtain ⟨hrm, hRm⟩ := error_measurable g p u lam hu.1 (zero_lt_one.trans_le hlam) hreg
    (finite_of_encard_le_coe hN)
  have hRa : AEStronglyMeasurable R (volume.restrict (Ω : Set Plane)) :=
    (aemeasurable_restrict_of_measurable_subtype
      (isOpen_extChartAt_target (I := model) p).measurableSet hRm).aestronglyMeasurable.mono_measure
      (Measure.restrict_mono hΩ le_rfl)
  obtain ⟨hFm, hFnorm⟩ := hscalar r hrm
  have hpoint : ∀ᵐ z ∂volume.restrict (Ω : Set Plane), ‖R z‖ ≤ B * ‖F z‖ := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with z hz
    have hF : F z = r ((extChartAt model p).symm z) := by
      dsimp only [F, chartScalarLocalization]
      calc
        _ = χ ((extChartAt model p).symm z) * r ((extChartAt model p).symm z) :=
          Subtype.val_injective.extend_apply _ _ ⟨z, hΩ hz⟩
        _ = _ := by rw [hone z hz, one_mul]
    rw [hF, show ‖r ((extChartAt model p).symm z)‖ = r ((extChartAt model p).symm z)
      from norm_norm _]
    exact hframe z (subset_closure hz) _
  have he := hglobal u lam hu hlam hm hreg hN (tracefreeBasis g)
  have hri : Integrable r (riemannianVolume g) := he.2.2.2.1
  have hrbound : eLpNorm r 1 (riemannianVolume g) ≤ ENNReal.ofReal (D / Real.sqrt lam) := by
    rw [eLpNorm_one_eq_lintegral_enorm hri.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm hri]
    simpa only [r, norm_norm] using ENNReal.ofReal_le_ofReal he.2.2.2.2.2.2
  have hRbound : eLpNorm R 1 (volume.restrict (Ω : Set Plane)) ≤
      ENNReal.ofReal (B * C * D / Real.sqrt lam) := by
    calc
      _ ≤ ENNReal.ofReal B * eLpNorm F 1 (volume.restrict (Ω : Set Plane)) :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul hRa hpoint 1
      _ ≤ ENNReal.ofReal B * eLpNorm F 1 volume := by
        gcongr
        exact Measure.restrict_le_self
      _ ≤ ENNReal.ofReal B * (ENNReal.ofReal C * eLpNorm r 1 (riemannianVolume g)) := by
        gcongr
      _ ≤ ENNReal.ofReal B * (ENNReal.ofReal C * ENNReal.ofReal (D / Real.sqrt lam)) := by
        gcongr
      _ = _ := by
        rw [← ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_mul hB]
        congr 1
        ring
  exact ⟨hRbound.trans_lt ENNReal.ofReal_lt_top, hRbound⟩

/-- The original weighted auxiliary tensor has the literal cutoff chart tests and
a uniform local L1 error bound for all admissible eigenfunctions. -/
public theorem exists_uniform_weightedAuxiliary_chart_tests (g : SmoothMetric M) :
  letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  ∀ (N : ℕ) (p : M) (χ : M → ℝ), ContMDiff model 𝓘(ℝ, ℝ) ∞ χ →
    tsupport χ ⊆ (extChartAt model p).source →
  ∀ Ω : TopologicalSpace.Opens Plane, IsCompact (closure (Ω : Set Plane)) →
    closure (Ω : Set Plane) ⊆ (extChartAt model p).target →
    (∀ z ∈ Ω, χ ((extChartAt model p).symm z) = 1) →
  ∃ L : ℝ, 0 ≤ L ∧ ∀ (u : M → ℝ) (lam : ℝ),
    1 ≤ lam → IsEigenfunction u lam → IsMorse u → ZeroIsRegular u →
    (criticalSet u).encard ≤ N →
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
  intro N p χ hχ hsource Ω hK hU hone
  obtain ⟨L, hL, herror⟩ := error_coordinate_bound g N p χ hχ hsource Ω hK hU hone
  refine ⟨L, hL, ?_⟩
  intro u lam hlam hu hm hreg hN
  obtain ⟨hR, hRbound⟩ := herror u lam hlam hu hm hreg hN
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
    (endomorphismDivergence (weightedAuxiliaryTensor u lam) ((extChartAt model p).symm z))
  change CanonicalWeakDivergenceTests g p Ω
    (endomorphismCoordinate p (weightedAuxiliaryTensor u lam)) D
  have hΩ : (Ω : Set Plane) ⊆ (extChartAt model p).target := subset_closure.trans hU
  have hpos : 0 < lam := zero_lt_one.trans_le hlam
  have hv : ContMDiff model 𝓘(ℝ, ℝ) ∞ v := log_energy_contMDiff u hu.1 hpos hreg
  have hweak := original_chart_tests g p Ω hΩ u lam hu hpos hreg
  obtain ⟨_, _, hglobal⟩ := exists_uniform_weightedAuxiliaryTensor_bounds g N
  have hdiv := (hglobal u lam hu hlam hm hreg hN (tracefreeBasis g)).1
  have hDeq (z : Plane) (hz : z ∈ Ω) : D₀ z = D z := by
    have hloc := cutoff_gradient_coordinates g p χ v hv Ω hΩ hone hz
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
    rw [hloc.1, hloc.2, hdiv, map_add]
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
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with z hz
    rw [hDeq z hz]
  exact ⟨h₁.congr heqtest, h₂, h₃, (integral_congr_ae heqtest).symm.trans heq⟩

end CriticalPoint
