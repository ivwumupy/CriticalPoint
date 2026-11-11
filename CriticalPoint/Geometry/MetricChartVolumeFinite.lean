module

public import CriticalPoint.Geometry.MetricChartVolume

/-!
# Actual chart volume is finite on compact chart subsets

For the actual smooth metric and Borel chart measure, a compact set contained
in the chart source has finite measure. Hausdorffness makes that compact set
Borel. The whole surface need not be compact, nonempty or connected; no global
measure or finiteness hypothesis is supplied. This is not a claim that an
entire chart has finite volume.

The genuine chart image of the compact set is compact by chart continuity.
The actual density is continuous on the target, so it has a finite real upper
bound on this compact image, including when the image is empty. The exact
chart-measure formula then bounds its lintegral by that finite constant times
canonical planar volume of the compact image. The latter is genuinely finite.
No global density measurability or boundedness outside the target is assumed.

Source: local coordinate Riemannian volume estimates needed for Gu–Yau's
geometric integration. Gluing and global total-volume finiteness remain
separate results; this supplies the compact local estimate for a finite cover.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

open Bundle Set MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M]

/-- The genuine chart measure is finite on every compact subset of its actual source. -/
theorem metricChartVolume_lt_top_of_isCompact
    (g : SmoothMetric M) (p : M) {K : Set M}
    (hK : IsCompact K) (hKS : K ⊆ (extChartAt model p).source) :
    metricChartVolume g p K < (⊤ : ℝ≥0∞) := by
  let A : Set Plane := (extChartAt model p) '' K
  have hA : IsCompact A := hK.image_of_continuousOn
    ((continuousOn_extChartAt (I := model) p).mono hKS)
  have hAU : A ⊆ (extChartAt model p).target := by
    rintro z ⟨y, hy, rfl⟩
    exact (extChartAt model p).map_source (hKS hy)
  obtain ⟨C, hC⟩ := hA.bddAbove_image
    ((metricDensity_pos_and_contDiffOn g p).2.continuousOn.mono hAU)
  rw [metricChartVolume_apply g p hK.measurableSet, inter_eq_left.mpr hKS]
  calc
    ∫⁻ z in A, ENNReal.ofReal (metricDensity g p z) ∂(volume : Measure Plane) ≤
        ∫⁻ _ in A, ENNReal.ofReal C ∂(volume : Measure Plane) :=
      setLIntegral_mono' hA.measurableSet fun z hz ↦
        ENNReal.ofReal_le_ofReal (hC ⟨z, hz, rfl⟩)
    _ = ENNReal.ofReal C * (volume : Measure Plane) A := setLIntegral_const _ _
    _ < (⊤ : ℝ≥0∞) := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hA.measure_lt_top

end CriticalPoint
