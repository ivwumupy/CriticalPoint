module

public import CriticalPoint.Geometry.SingularAuxiliaryEstimates
import CriticalPoint.Geometry.SurfaceCutoffLocalizationLp
import CriticalPoint.Geometry.MetricChartUniformBounds
import CriticalPoint.Geometry.ChartEnergyPairing
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Tactic

/-!
# Auxiliary divergence error in charts with finite critical sets

Finite critical sets give measurability of the actual auxiliary error even when
energy vanishes. A supplied Lorentzian energy bound controls its intrinsic L1
norm. Compact metric bounds and the original-volume cutoff comparison then give
a uniform coordinate L1 bound of order one over the square root of the eigenvalue.
No Morse or regular-zero assumption is used.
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

omit [CompactSpace M] in
private theorem error_measurable (g : SmoothMetric M) (p : M) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∀ (u : M → ℝ) (lam : ℝ), ContMDiff model 𝓘(ℝ, ℝ) ∞ u →
    0 < lam → (criticalSet u).Finite →
    Measurable (fun x ↦ ‖auxiliaryDivergenceError u lam x‖) ∧
    Measurable (fun z : (extChartAt model p).target ↦
      (trivializationAt Plane (TangentSpace model : M → Type _) p).continuousLinearMapAt ℝ
        ((extChartAt model p).symm z) (auxiliaryDivergenceError u lam ((extChartAt model p).symm z))) := by
  let _finiteCriticalChartErrorMetric : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro u lam hu hlam hcritical
  have hs := fun (x : M) (hx : x ∉ criticalSet u) ↦
    (auxiliary_fields_contMDiffAt_of_not_critical u lam hu hlam hx).2.2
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
  let _finiteCriticalChartErrorMetric : RiemannianBundle (TangentSpace model : M → Type _) :=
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

/-- A uniform Lorentzian bound controls the original auxiliary error in every
fixed cutoff chart, including finite critical sets where the energy can vanish. -/
public theorem exists_auxiliary_error_coordinate_bound_of_lorentzian_estimate
    (g : SmoothMetric M) (D : ℝ) (hD : 0 ≤ D) (p : M)
    (χ : M → ℝ) (hχ : ContMDiff model 𝓘(ℝ, ℝ) ∞ χ)
    (hsource : tsupport χ ⊆ (extChartAt model p).source)
    (Ω : TopologicalSpace.Opens Plane) (hK : IsCompact (closure (Ω : Set Plane)))
    (hU : closure (Ω : Set Plane) ⊆ (extChartAt model p).target)
    (hone : ∀ z ∈ Ω, χ ((extChartAt model p).symm z) = 1) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (u : M → ℝ) (lam : ℝ),
      1 ≤ lam → IsEigenfunction u lam → (criticalSet u).Finite →
      let Q : M → ℝ := fun x ↦ weightedLogEnergyGradient u lam x ^ 2 /
        (1 + Real.log (energy lam (u x) (gradient u x)) ^ 2)
      Integrable Q (riemannianVolume g) →
      (∫ x, Q x ∂riemannianVolume g) ≤ D →
      let R := fun z ↦ (trivializationAt Plane (TangentSpace model : M → Type _) p).continuousLinearMapAt ℝ
        ((extChartAt model p).symm z) (auxiliaryDivergenceError u lam ((extChartAt model p).symm z))
      MemLp R 1 (volume.restrict (Ω : Set Plane)) ∧
      eLpNorm R 1 (volume.restrict (Ω : Set Plane)) ≤ ENNReal.ofReal (L / Real.sqrt lam) := by
  let _finiteCriticalChartErrorMetric : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨B, hB, hframe⟩ := exists_error_frame_bound g p _ hK hU
  obtain ⟨C, hC, hscalar, _⟩ := exists_surface_cutoff_localization_lp_bounds g p χ hχ
    hsource 1 le_rfl (by norm_num)
  obtain ⟨K, hKpos, hglobal⟩ := weightedAuxiliaryTensor_bounds_of_lorentzian_estimate g D hD
  refine ⟨B * C * K, mul_nonneg (mul_nonneg hB hC.le) hKpos.le, ?_⟩
  intro u lam hlam hu hS
  dsimp only
  intro hQ hQD
  let r := fun x ↦ ‖auxiliaryDivergenceError u lam x‖
  let R := fun z ↦ (trivializationAt Plane (TangentSpace model : M → Type _) p).continuousLinearMapAt ℝ
    ((extChartAt model p).symm z) (auxiliaryDivergenceError u lam ((extChartAt model p).symm z))
  let F := chartScalarLocalization p (fun x ↦ χ x * r x)
  have hΩ : (Ω : Set Plane) ⊆ (extChartAt model p).target := subset_closure.trans hU
  obtain ⟨hrm, hRm⟩ := error_measurable g p u lam hu.1 (zero_lt_one.trans_le hlam) hS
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
  have he := hglobal u lam hu hlam hS hQ hQD (tracefreeBasis g)
  have hri : Integrable r (riemannianVolume g) := he.2.2.1
  have hrbound : eLpNorm r 1 (riemannianVolume g) ≤ ENNReal.ofReal (K / Real.sqrt lam) := by
    rw [eLpNorm_one_eq_lintegral_enorm hri.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm hri]
    simpa only [r, norm_norm] using ENNReal.ofReal_le_ofReal he.2.2.2.2.2
  have hRbound : eLpNorm R 1 (volume.restrict (Ω : Set Plane)) ≤
      ENNReal.ofReal (B * C * K / Real.sqrt lam) := by
    calc
      _ ≤ ENNReal.ofReal B * eLpNorm F 1 (volume.restrict (Ω : Set Plane)) :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul hRa hpoint 1
      _ ≤ ENNReal.ofReal B * eLpNorm F 1 volume := by
        gcongr
        exact Measure.restrict_le_self
      _ ≤ ENNReal.ofReal B * (ENNReal.ofReal C * eLpNorm r 1 (riemannianVolume g)) := by
        gcongr
      _ ≤ ENNReal.ofReal B * (ENNReal.ofReal C * ENNReal.ofReal (K / Real.sqrt lam)) := by
        gcongr
      _ = _ := by
        rw [← ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_mul hB]
        congr 1
        ring
  exact ⟨hRbound.trans_lt ENNReal.ofReal_lt_top, hRbound⟩

end CriticalPoint
