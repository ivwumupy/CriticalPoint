module

public import CriticalPoint.Geometry.MetricChartVolumeIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Genuine scalar Bochner integration through metric charts

For an actually measurable real function integrable against the genuine chart
volume, its true inverse-chart pullback times the actual metric density is
integrable on the true target for canonical planar volume, and the two Bochner
integrals agree. No compactness, Hausdorffness, whole-chart finite mass, or
global inverse/density measurability is assumed.

The target-subtype inverse and density supply restricted measurability. The
proved nonnegative chart transport, applied to the actual norm, gives weighted
coordinate L1 from original L1. Only after establishing both genuine L1 facts
do we apply the native positive/negative-part Bochner decomposition, again
using nonnegative chart transport and the density's actual target positivity.
No scalar equality relies on default zero values for nonintegrable integrals.
Source: the standard metric-chart integration formula used in Gu–Yau's surface
integrals. Global divergence and the paper's final theorems remain separate.
-/

public section

open Bundle Set MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]

/-- Genuine chart-volume Bochner transport, including derived coordinate L1. -/
theorem integral_metricChartVolume (g : SmoothMetric M) (p : M)
    (f : M → ℝ) (hf : Measurable f) (hfi : Integrable f (metricChartVolume g p)) :
    IntegrableOn (fun z : Plane ↦ metricDensity g p z * f ((extChartAt model p).symm z))
        (extChartAt model p).target (volume : Measure Plane) ∧
      (∫ x, f x ∂metricChartVolume g p) =
        ∫ z in (extChartAt model p).target,
          metricDensity g p z * f ((extChartAt model p).symm z) ∂(volume : Measure Plane) := by
  let U : Set Plane := (extChartAt model p).target
  let W : Plane → ℝ := fun z ↦ metricDensity g p z * f ((extChartAt model p).symm z)
  have hU : MeasurableSet U := (isOpen_extChartAt_target (I := model) p).measurableSet
  have hi : Measurable (fun z : U ↦ (extChartAt model p).symm z) :=
    (continuousOn_extChartAt_symm (I := model) p).domRestrict.measurable
  have hρ : Measurable (fun z : U ↦ metricDensity g p z) :=
    (metricDensity_pos_and_contDiffOn g p).2.continuousOn.domRestrict.measurable
  have hρ0 (z : Plane) (hz : z ∈ U) : 0 ≤ metricDensity g p z :=
    ((metricDensity_pos_and_contDiffOn g p).1 z hz).le
  have hWmeas : AEMeasurable W ((volume : Measure Plane).restrict U) :=
    aemeasurable_restrict_of_measurable_subtype hU (hρ.mul (hf.comp hi))
  have hn : (∫⁻ z in U, ENNReal.ofReal ‖W z‖ ∂(volume : Measure Plane)) =
      ∫⁻ x, ENNReal.ofReal ‖f x‖ ∂metricChartVolume g p := by
    rw [lintegral_metricChartVolume g p _ hf.norm.ennreal_ofReal]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hU] with z hz
    change ENNReal.ofReal ‖metricDensity g p z * f ((extChartAt model p).symm z)‖ =
      ENNReal.ofReal ‖f ((extChartAt model p).symm z)‖ * ENNReal.ofReal (metricDensity g p z)
    rw [norm_mul, Real.norm_of_nonneg (hρ0 z hz), ENNReal.ofReal_mul (hρ0 z hz), mul_comm]
  have hWfin : HasFiniteIntegral W ((volume : Measure Plane).restrict U) := by
    rw [hasFiniteIntegral_iff_norm, hn]
    exact (hasFiniteIntegral_iff_norm f).mp hfi.hasFiniteIntegral
  have hWi : Integrable W ((volume : Measure Plane).restrict U) :=
    ⟨hWmeas.aestronglyMeasurable, hWfin⟩
  have hpos : (∫⁻ x, ENNReal.ofReal (f x) ∂metricChartVolume g p) =
      ∫⁻ z in U, ENNReal.ofReal (W z) ∂(volume : Measure Plane) := by
    rw [lintegral_metricChartVolume g p _ hf.ennreal_ofReal]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hU] with z hz
    change ENNReal.ofReal (f ((extChartAt model p).symm z)) *
        ENNReal.ofReal (metricDensity g p z) =
      ENNReal.ofReal (metricDensity g p z * f ((extChartAt model p).symm z))
    rw [ENNReal.ofReal_mul (hρ0 z hz), mul_comm]
  have hneg : (∫⁻ x, ENNReal.ofReal (-f x) ∂metricChartVolume g p) =
      ∫⁻ z in U, ENNReal.ofReal (-W z) ∂(volume : Measure Plane) := by
    rw [lintegral_metricChartVolume g p (fun x ↦ ENNReal.ofReal (-f x))
      (by simpa only [Pi.neg_apply] using hf.neg.ennreal_ofReal)]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hU] with z hz
    change ENNReal.ofReal (-f ((extChartAt model p).symm z)) *
        ENNReal.ofReal (metricDensity g p z) =
      ENNReal.ofReal (-(metricDensity g p z * f ((extChartAt model p).symm z)))
    rw [← mul_neg, ENNReal.ofReal_mul (hρ0 z hz), mul_comm]
  refine ⟨hWi, ?_⟩
  change (∫ x, f x ∂metricChartVolume g p) = ∫ z, W z ∂(volume : Measure Plane).restrict U
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hfi,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hWi, hpos, hneg]

end CriticalPoint
