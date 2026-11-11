module

public import CriticalPoint.Geometry.MetricChartVolume
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# Nonnegative integration for actual chart volume

For a measurable nonnegative extended-real function on the actual smooth Borel
surface, integration against `metricChartVolume g p` equals the coordinate
integral of the function composed with the true inverse chart, multiplied by
the actual coordinate metric density, over the chart target. The planar measure
is canonical Euclidean volume. No compactness, Hausdorffness, finite integral,
or measurability of the inverse or density outside the target is assumed.

The inverse restricted to the target subtype is continuous and measurable.
The open target makes its inclusion a measurable embedding, so the native
map and subtype-comap integration formulas apply to the real measure branches.
Native restriction/withDensity identities remove the repeated target
restriction. Density and composed integrand are measurable on the target
subtype, hence almost everywhere measurable for the restricted planar volume;
the native withDensity integral formula then gives exactly the coordinate
weight. The integral may be infinite.

Source: standard coordinate Riemannian integration underlying Gu–Yau's
geometric integral arguments. This is the nonnegative integration interface
for the proved local chart measure, not a Bochner formula, a global divergence
theorem, or a claim that a whole chart has finite volume.
-/

public section

open Bundle Set MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]

/-- Integrate a measurable nonnegative function against the actual chart volume
using canonical planar volume and the actual target-local metric density. -/
theorem lintegral_metricChartVolume (g : SmoothMetric M) (p : M)
    (f : M → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x ∂metricChartVolume g p) =
      ∫⁻ z in (extChartAt model p).target,
        f ((extChartAt model p).symm z) * ENNReal.ofReal (metricDensity g p z)
          ∂(volume : Measure Plane) := by
  let U : Set Plane := (extChartAt model p).target
  have hU : MeasurableSet U := (isOpen_extChartAt_target (I := model) p).measurableSet
  have hi : Measurable (fun z : U ↦ (extChartAt model p).symm z) :=
    (continuousOn_extChartAt_symm (I := model) p).domRestrict.measurable
  have hρ : AEMeasurable (fun z ↦ ENNReal.ofReal (metricDensity g p z))
      ((volume : Measure Plane).restrict U) :=
    aemeasurable_restrict_of_measurable_subtype hU
      (metricDensity_pos_and_contDiffOn g p).2.continuousOn.domRestrict.measurable.ennreal_ofReal
  have hfi : AEMeasurable (fun z ↦ f ((extChartAt model p).symm z))
      ((volume : Measure Plane).restrict U) :=
    aemeasurable_restrict_of_measurable_subtype hU (hf.comp hi)
  change (∫⁻ x, f x ∂((((volume : Measure Plane).restrict U).withDensity
      (fun z ↦ ENNReal.ofReal (metricDensity g p z))).comap (Subtype.val : U → Plane)).map
        (fun z : U ↦ (extChartAt model p).symm z)) = _
  rw [lintegral_map hf hi,
    lintegral_subtype_comap hU (fun z ↦ f ((extChartAt model p).symm z)),
    restrict_withDensity hU, Measure.restrict_restrict_of_subset (Set.Subset.rfl),
    lintegral_withDensity_eq_lintegral_mul₀ hρ hfi]
  simp only [Pi.mul_apply, mul_comm, U]

end CriticalPoint
