module

public import CriticalPoint.Analysis.TensorCoordinateMeasurability
public import CriticalPoint.Geometry.EndomorphismCoordinates
public import CriticalPoint.Spectral.TracefreeFieldData
public import CriticalPoint.Geometry.SurfaceCutoffLocalizationLp
import CriticalPoint.Geometry.MetricChartUniformBounds
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Tactic

/-!
# Lp bounds for measurable endomorphisms in a genuine chart

Smooth scalar cutoffs supported in a canonical chart transfer the intrinsic
Hilbert--Schmidt Lp norm of any chart-measurable tangent endomorphism to its
coordinate operator Lp norm. The constant depends on the metric, chart, cutoff
and finite exponent, and is chosen before the endomorphism field. No smoothness,
symmetry or trace condition is imposed on that field.

The proof combines compact chart frame bounds, operator norm bounded by the
Hilbert--Schmidt norm, scalar localization and actual Riemannian measure
transport. An almost-everywhere measurable intrinsic norm is sufficient.
This supplies the chart conversion in the finite-singularity extension of
Gu–Yau's auxiliary tensor correction argument.
-/

@[expose] public section
open Bundle ContinuousLinearMap MeasureTheory Filter Set
open scoped Manifold ContDiff Topology ENNReal
noncomputable section
namespace CriticalPoint
namespace MeasurableTensorChartBound

private lemma hs_apply_le {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (b : OrthonormalBasis (Fin 2) ℝ E) (A : E →L[ℝ] F) (v : E) :
    ‖A v‖ ^ 2 ≤ (∑ i, ‖A (b i)‖ ^ 2) * ‖v‖ ^ 2 := by
  have hrepr : v = ∑ i, inner ℝ (b i) v • b i := (b.sum_repr' v).symm
  have hinner (w : F) : inner ℝ (A v) w ^ 2 ≤
      (∑ i, inner ℝ (A (b i)) w ^ 2) * ‖v‖ ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i ↦ inner ℝ (A (b i)) w) (fun i ↦ inner ℝ (b i) v)
    rw [b.sum_sq_inner_right v] at h
    have heq : inner ℝ (A v) w = ∑ i, inner ℝ (A (b i)) w * inner ℝ (b i) v := by
      calc
        _ = inner ℝ (A (∑ i, inner ℝ (b i) v • b i)) w := congrArg (fun z ↦ inner ℝ (A z) w) hrepr
        _ = _ := by
          rw [map_sum, sum_inner]
          apply Finset.sum_congr rfl
          intro i _
          rw [map_smul, real_inner_smul_left, mul_comm]
    rwa [heq]
  have h := hinner (A v)
  have hbound : (∑ i, inner ℝ (A (b i)) (A v) ^ 2) ≤
      (∑ i, ‖A (b i)‖ ^ 2) * ‖A v‖ ^ 2 := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    have h := norm_inner_le_norm (𝕜 := ℝ) (A (b i)) (A v)
    have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h
    simpa only [Real.norm_eq_abs, sq_abs, mul_pow] using hs
  rw [real_inner_self_eq_norm_sq] at h
  by_cases hv : ‖A v‖ = 0
  · simpa only [hv, zero_pow (by decide : 2 ≠ 0)] using
      mul_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg ‖A (b i)‖) (sq_nonneg ‖v‖)
  · have hp := sq_pos_of_ne_zero hv
    nlinarith [mul_le_mul_of_nonneg_right hbound (sq_nonneg ‖v‖)]

private lemma hs_opNorm_le {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (b : OrthonormalBasis (Fin 2) ℝ E) (A : E →L[ℝ] F) :
    ‖A‖ ≤ Real.sqrt (∑ i, ‖A (b i)‖ ^ 2) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro v
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
  exact hs_apply_le b A v

private theorem metric_frame_opNorm_bounds
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃L[ℝ] F) {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hquad : ∀ v : F, c * ‖v‖ ^ 2 ≤ ‖e.symm v‖ ^ 2 ∧
      ‖e.symm v‖ ^ 2 ≤ C * ‖v‖ ^ 2) :
    ‖(e.symm : F →L[ℝ] E)‖ ≤ Real.sqrt C ∧
      ‖(e : E →L[ℝ] F)‖ ≤ Real.sqrt c⁻¹ := by
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro v
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hC]
    exact (hquad v).2
  · apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro v
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr hc.le)]
    have h := mul_le_mul_of_nonneg_left (hquad (e v)).1 (inv_nonneg.mpr hc.le)
    simpa only [e.symm_apply_apply, ContinuousLinearEquiv.coe_apply,
      ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] using h

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

private theorem exists_chart_frame_opNorm_bounds (g : SmoothMetric M) (p : M)
    (K : Set Plane) (hK : IsCompact K) (hU : K ⊆ (extChartAt model p).target) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ z ∈ K,
      ‖(trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ
        ((extChartAt model p).symm z)‖ ≤ A ∧
      ‖(trivializationAt Plane (TangentSpace model : M → Type _) p).continuousLinearMapAt ℝ
        ((extChartAt model p).symm z)‖ ≤ B := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨c, C, hc, hcC, hquad⟩ := exists_metricChart_uniformBounds g p K hK hU
  refine ⟨Real.sqrt C, Real.sqrt c⁻¹, Real.sqrt_nonneg _, Real.sqrt_nonneg _, ?_⟩
  intro z hz
  have hx : (extChartAt model p).symm z ∈
      (trivializationAt Plane (TangentSpace model : M → Type _) p).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt model p).map_target (hU hz)
  let e := (trivializationAt Plane (TangentSpace model : M → Type _) p).continuousLinearEquivAt ℝ
    ((extChartAt model p).symm z) hx
  have hq (v : Plane) : c * ‖v‖ ^ 2 ≤ ‖e.symm v‖ ^ 2 ∧
      ‖e.symm v‖ ^ 2 ≤ C * ‖v‖ ^ 2 := by
    have h := (hquad z hz).2.2 v
    change c * ‖v‖ ^ 2 ≤ inner ℝ
      ((trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ
        ((extChartAt model p).symm z) v)
      ((trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ
        ((extChartAt model p).symm z) v) ∧ inner ℝ
      ((trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ
        ((extChartAt model p).symm z) v)
      ((trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ
        ((extChartAt model p).symm z) v) ≤ C * ‖v‖ ^ 2 at h
    simpa only [e, Trivialization.symm_continuousLinearEquivAt_eq,
      real_inner_self_eq_norm_sq] using h
  have h := metric_frame_opNorm_bounds e hc (hc.le.trans hcC) hq
  simpa only [e, Trivialization.coe_continuousLinearEquivAt_eq',
    Trivialization.symm_continuousLinearEquivAt_eq'] using h


variable [RiemannianBundle (TangentSpace model : M → Type _)]

theorem coordinate_norm_le (p : M)
    (U : ∀ x : M,TangentSpace model x →L[ℝ]TangentSpace model x) (z : Plane)
    (b : OrthonormalBasis (Fin 2) ℝ (TangentSpace model ((extChartAt model p).symm z))) :
    ‖endomorphismCoordinate p U z‖≤
      ‖(trivializationAt Plane (TangentSpace model : M → Type _) p).continuousLinearMapAt ℝ
        ((extChartAt model p).symm z)‖*
      ‖(trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ
        ((extChartAt model p).symm z)‖*
      Real.sqrt (∑ i,‖U ((extChartAt model p).symm z) (b i)‖^2) := by
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  let x := (extChartAt model p).symm z
  change ‖(τ.continuousLinearMapAt ℝ x).comp ((U x).comp (τ.symmL ℝ x))‖≤_
  calc
    _ ≤ ‖τ.continuousLinearMapAt ℝ x‖*(‖U x‖*‖τ.symmL ℝ x‖) :=
      (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ ‖τ.continuousLinearMapAt ℝ x‖*(Real.sqrt (∑ i,‖U x (b i)‖^2)*‖τ.symmL ℝ x‖) := by
      gcongr
      exact hs_opNorm_le b (U x)
    _ = _ := by ring

end MeasurableTensorChartBound

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [CompactSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]

/-- An almost-everywhere surface identity holds in Lebesgue coordinates on the chart target. -/
public theorem ae_inverse_chart_of_riemannianVolume (g : SmoothMetric M) (p : M) (P : M → Prop)
    (hP : ∀ᵐ x ∂riemannianVolume g, P x) :
    ∀ᵐ z ∂(volume : Measure Plane).restrict (extChartAt model p).target,
      P ((extChartAt model p).symm z) := by
  let U : Set Plane := (extChartAt model p).target
  let ρ : Plane → ENNReal := fun z ↦ ENNReal.ofReal (metricDensity g p z)
  let ν : Measure Plane := ((volume : Measure Plane).restrict U).withDensity ρ
  have hU : MeasurableSet U := (isOpen_extChartAt_target (I := model) p).measurableSet
  have hi : Measurable (fun z : U ↦ (extChartAt model p).symm z) :=
    (continuousOn_extChartAt_symm (I := model) p).domRestrict.measurable
  have hvol : (riemannianVolume g).restrict (extChartAt model p).source =
      metricChartVolume g p :=
    (Classical.choose_spec (existsUnique_riemannianVolume g).exists) p
  have hPc : ∀ᵐ x ∂metricChartVolume g p, P x := by
    rw [← hvol]
    exact ae_restrict_of_ae hP
  have hPi : ∀ᵐ z : U ∂ν.comap (Subtype.val : U → Plane), P ((extChartAt model p).symm z) :=
    ae_of_ae_map hi.aemeasurable hPc
  have hPν : ∀ᵐ z ∂ν, P ((extChartAt model p).symm z) := by
    have hv : ∀ᵐ z ∂ν.restrict U, P ((extChartAt model p).symm z) :=
      (ae_restrict_iff_subtype hU).2 hPi
    have hrestrict : ν.restrict U = ν := by
      dsimp only [ν]
      rw [restrict_withDensity hU, Measure.restrict_restrict_of_subset (Subset.rfl)]
    rwa [hrestrict] at hv
  have hρ : AEMeasurable ρ ((volume : Measure Plane).restrict U) :=
    aemeasurable_restrict_of_measurable_subtype hU
      (metricDensity_pos_and_contDiffOn g p).2.continuousOn.domRestrict.measurable.ennreal_ofReal
  have hρpos : ∀ᵐ z ∂(volume : Measure Plane).restrict U, ρ z ≠ 0 := by
    filter_upwards [ae_restrict_mem hU] with z hz
    exact ne_of_gt (ENNReal.ofReal_pos.mpr ((metricDensity_pos_and_contDiffOn g p).1 z hz))
  exact (withDensity_absolutelyContinuous' hρ hρpos).ae_le hPν


omit [IsManifold model ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
private lemma scalarLocalization_on_target (p : M) (f : M → ℝ) {z : Plane}
    (hz : z ∈ (extChartAt model p).target) :
    chartScalarLocalization p f z = f ((extChartAt model p).symm z) := by
  dsimp only [chartScalarLocalization]
  exact Subtype.val_injective.extend_apply _ _ ⟨z, hz⟩

omit [IsManifold model ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
private lemma scalarLocalization_off_target (p : M) (f : M → ℝ) {z : Plane}
    (hz : z ∉ (extChartAt model p).target) : chartScalarLocalization p f z = 0 := by
  dsimp only [chartScalarLocalization]
  refine Function.extend_apply' _ _ _ ?_
  rintro ⟨y, hy⟩
  exact hz (hy ▸ y.property)

private theorem scalarLocalization_congr_ae (g : SmoothMetric M) (p : M)
    (χ f h : M → ℝ) (heq : f =ᵐ[riemannianVolume g] h) :
    chartScalarLocalization p (fun x ↦ χ x * f x) =ᵐ[volume]
      chartScalarLocalization p (fun x ↦ χ x * h x) := by
  have hlocal := ae_inverse_chart_of_riemannianVolume g p (fun x ↦ f x = h x) heq
  have hi := (ae_restrict_iff' (isOpen_extChartAt_target (I := model) p).measurableSet).mp hlocal
  filter_upwards [hi] with z hz
  by_cases hzt : z ∈ (extChartAt model p).target
  · rw [scalarLocalization_on_target p _ hzt, scalarLocalization_on_target p _ hzt,
      hz hzt]
  · rw [scalarLocalization_off_target p _ hzt, scalarLocalization_off_target p _ hzt]

private theorem exists_scalar_cutoff_ae_bound (g : SmoothMetric M) (p : M)
    (χ : M → ℝ) (hχ : ContMDiff model 𝓘(ℝ, ℝ) ∞ χ)
    (hs : tsupport χ ⊆ (extChartAt model p).source)
    (q : ℝ≥0∞) (hq : 1 ≤ q) (hqtop : q ≠ ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : M → ℝ, AEStronglyMeasurable f (riemannianVolume g) →
      AEStronglyMeasurable (chartScalarLocalization p (fun x ↦ χ x * f x)) volume ∧
      eLpNorm (chartScalarLocalization p (fun x ↦ χ x * f x)) q volume ≤
        ENNReal.ofReal C * eLpNorm f q (riemannianVolume g) := by
  obtain ⟨C, hC, hb, _⟩ := exists_surface_cutoff_localization_lp_bounds g p χ hχ hs q hq hqtop
  refine ⟨C, hC, ?_⟩
  intro f hf
  let f' := hf.mk f
  have he : f =ᵐ[riemannianVolume g] f' := hf.ae_eq_mk
  have hec := scalarLocalization_congr_ae g p χ f f' he
  obtain ⟨hm, hn⟩ := hb f' hf.measurable_mk
  refine ⟨hm.aestronglyMeasurable.congr hec.symm, ?_⟩
  rw [eLpNorm_congr_ae hec, eLpNorm_congr_ae he]
  exact hn

open MeasurableTensorChartBound in
/-- The true cutoff coordinate operator norm is bounded by the intrinsic
Hilbert--Schmidt norm, with a constant independent of the measurable field. -/
theorem exists_measurable_tensor_cutoff_lp_bound (g : SmoothMetric M) (p : M)
    (χ : M → ℝ) (hχ : ContMDiff model 𝓘(ℝ, ℝ) ∞ χ)
    (hsource : tsupport χ ⊆ (extChartAt model p).source)
    (q : ℝ≥0∞) (hq : 1 ≤ q) (hqtop : q ≠ ⊤) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (T : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x),
        SectionChartMeasurable (F := Plane →L[ℝ] Plane) T →
        AEStronglyMeasurable (tracefreeFieldMassNorm g T) (riemannianVolume g) →
        eLpNorm (fun z ↦ chartScalarLocalization p χ z •
          endomorphismCoordinate p T z) q volume ≤
          ENNReal.ofReal C * eLpNorm (tracefreeFieldMassNorm g T) q (riemannianVolume g) := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let K : Set Plane := (extChartAt model p) '' tsupport χ
  obtain ⟨hK, hKt, hLocK⟩ := chartScalarLocalization_fixedSupport p χ
    (HasCompactSupport.of_compactSpace _) hsource
  obtain ⟨A, B, hA, hB, hframe⟩ := exists_chart_frame_opNorm_bounds g p K hK hKt
  obtain ⟨L, hL, hlocal⟩ := exists_scalar_cutoff_ae_bound g p χ hχ hsource q hq hqtop
  refine ⟨1 + (B * A) * L, by positivity, ?_⟩
  intro T hTm hT
  have hTm : AEStronglyMeasurable (fun z ↦ chartScalarLocalization p χ z •
      endomorphismCoordinate p T z) volume :=
    (measurable_localized_endomorphismCoordinate p χ hχ.continuous T hTm).aestronglyMeasurable
  let S := tracefreeFieldMassNorm g T
  let F : Plane → Plane →L[ℝ] Plane := fun z ↦
    chartScalarLocalization p χ z • endomorphismCoordinate p T z
  have hsupport : tsupport (chartScalarLocalization p χ) ⊆ K := by
    simpa only [mul_one] using hLocK (fun _ ↦ (1 : ℝ))
  have hpoint (z : Plane) : ‖F z‖ ≤ (B * A) *
      ‖chartScalarLocalization p (fun x ↦ χ x * S x) z‖ := by
    by_cases hc : chartScalarLocalization p χ z = 0
    · change ‖chartScalarLocalization p χ z • endomorphismCoordinate p T z‖ ≤ _
      rw [hc]
      have heq : (0 : ℝ) • endomorphismCoordinate p T z = 0 := by ext w; simp
      rw [heq, norm_zero]
      positivity
    · have hzK : z ∈ K := hsupport (subset_tsupport _ hc)
      have hz := hKt hzK
      have hcoord := coordinate_norm_le p T z (tracefreeBasis g ((extChartAt model p).symm z))
      have hbound : ‖endomorphismCoordinate p T z‖ ≤
          (B * A) * S ((extChartAt model p).symm z) := by
        apply hcoord.trans
        exact mul_le_mul_of_nonneg_right (mul_le_mul (hframe z hzK).2 (hframe z hzK).1
          (ContinuousLinearMap.opNorm_nonneg _) hB) (Real.sqrt_nonneg _)
      change ‖chartScalarLocalization p χ z • endomorphismCoordinate p T z‖ ≤ _
      rw [_root_.norm_smul, scalarLocalization_on_target p χ hz,
        scalarLocalization_on_target p (fun x ↦ χ x * S x) hz]
      rw [norm_mul, Real.norm_eq_abs (S ((extChartAt model p).symm z)),
        abs_of_nonneg (show 0 ≤ S ((extChartAt model p).symm z) from Real.sqrt_nonneg _)]
      calc
        _ ≤ ‖χ ((extChartAt model p).symm z)‖ * ((B * A) * S ((extChartAt model p).symm z)) :=
          mul_le_mul_of_nonneg_left hbound (norm_nonneg _)
        _ = _ := by ring
  have hb : eLpNorm F q volume ≤ ENNReal.ofReal (B * A) *
      eLpNorm (chartScalarLocalization p (fun x ↦ χ x * S x)) q volume :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul hTm (Eventually.of_forall hpoint) q
  calc
    _ ≤ ENNReal.ofReal (B * A) * (ENNReal.ofReal L * eLpNorm S q (riemannianVolume g)) :=
      hb.trans (mul_le_mul_right (hlocal S hT).2 _)
    _ = ENNReal.ofReal ((B * A) * L) * eLpNorm S q (riemannianVolume g) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg hB hA)]
    _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _

/-- On any measurable part of the chart where the cutoff equals one, the raw
coordinates have the same uniform intrinsic-to-coordinate Lp bound. -/
theorem exists_measurable_tensor_chart_lp_bound (g : SmoothMetric M) (p : M)
    (χ : M → ℝ) (hχ : ContMDiff model 𝓘(ℝ, ℝ) ∞ χ)
    (hsource : tsupport χ ⊆ (extChartAt model p).source)
    (Ω : Set Plane) (hΩm : MeasurableSet Ω) (hΩ : Ω ⊆ (extChartAt model p).target)
    (hplateau : ∀ z ∈ Ω, χ ((extChartAt model p).symm z) = 1)
    (q : ℝ≥0∞) (hq : 1 ≤ q) (hqtop : q ≠ ⊤) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (T : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x),
        SectionChartMeasurable (F := Plane →L[ℝ] Plane) T →
        AEStronglyMeasurable (tracefreeFieldMassNorm g T) (riemannianVolume g) →
        AEStronglyMeasurable (endomorphismCoordinate p T) (volume.restrict Ω) ∧
        eLpNorm (endomorphismCoordinate p T) q (volume.restrict Ω) ≤
          ENNReal.ofReal C * eLpNorm (tracefreeFieldMassNorm g T) q (riemannianVolume g) := by
  obtain ⟨C, hC, hb⟩ := exists_measurable_tensor_cutoff_lp_bound g p χ hχ hsource q hq hqtop
  refine ⟨C, hC, ?_⟩
  intro T hTm hT
  let F : Plane → Plane →L[ℝ] Plane := fun z ↦
    chartScalarLocalization p χ z • endomorphismCoordinate p T z
  have hm : AEStronglyMeasurable F volume :=
    (measurable_localized_endomorphismCoordinate p χ hχ.continuous T hTm).aestronglyMeasurable
  have he : F =ᵐ[volume.restrict Ω] endomorphismCoordinate p T := by
    filter_upwards [ae_restrict_mem hΩm] with z hz
    dsimp only [F]
    rw [scalarLocalization_on_target p χ (hΩ hz), hplateau z hz]
    ext w
    simp
  refine ⟨hm.restrict.congr he, ?_⟩
  rw [← eLpNorm_congr_ae he]
  exact (eLpNorm_mono_measure F Measure.restrict_le_self).trans (hb T hTm hT)

/-- Every relatively compact measurable chart patch has an intrinsic-to-coordinate
Lp norm bound for all chart-measurable endomorphism fields. -/
theorem exists_measurable_tensor_patch_lp_bound (g : SmoothMetric M) (p : M)
    (Ω : Set Plane) (hΩm : MeasurableSet Ω) (hΩc : IsCompact (closure Ω))
    (hΩt : closure Ω ⊆ (extChartAt model p).target)
    (q : ℝ≥0∞) (hq : 1 ≤ q) (hqtop : q ≠ ⊤) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (T : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x),
        SectionChartMeasurable (F := Plane →L[ℝ] Plane) T →
        AEStronglyMeasurable (tracefreeFieldMassNorm g T) (riemannianVolume g) →
        AEStronglyMeasurable (endomorphismCoordinate p T) (volume.restrict Ω) ∧
        eLpNorm (endomorphismCoordinate p T) q (volume.restrict Ω) ≤
          ENNReal.ofReal C * eLpNorm (tracefreeFieldMassNorm g T) q (riemannianVolume g) := by
  let K : Set M := (extChartAt model p).symm '' closure Ω
  have hK : IsCompact K := hΩc.image_of_continuousOn
    ((continuousOn_extChartAt_symm (I := model) p).mono hΩt)
  have hKs : K ⊆ (extChartAt model p).source := by
    rintro x ⟨z, hz, rfl⟩
    exact (extChartAt model p).map_target (hΩt hz)
  obtain ⟨χ, hzero, hone, _⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) model
      (isOpen_extChartAt_source (I := model) p).isClosed_compl hK.isClosed
      (disjoint_compl_left_iff_subset.mpr hKs)
  have hχs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source := by
    intro x hx
    by_contra hs
    have he : (χ : M → ℝ) =ᶠ[𝓝 x] 0 := hzero.filter_mono (nhds_le_nhdsSet hs)
    exact (notMem_tsupport_iff_eventuallyEq.mpr he) hx
  have hχone : ∀ z ∈ Ω, χ ((extChartAt model p).symm z) = 1 := by
    intro z hz
    have hx : (extChartAt model p).symm z ∈ K := ⟨z, subset_closure hz, rfl⟩
    exact (hone.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds
  exact exists_measurable_tensor_chart_lp_bound g p χ χ.contMDiff hχs Ω hΩm
    (subset_closure.trans hΩt) hχone q hq hqtop

end CriticalPoint
