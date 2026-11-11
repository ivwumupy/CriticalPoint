module

public import CriticalPoint.Geometry.RiemannianVolume
public import CriticalPoint.Geometry.ConformalMetricDensity
public import CriticalPoint.Geometry.MetricChartVolumeIntegral

/-!
# The actual conformal Riemannian volume

On the original compact Hausdorff smooth Borel surface, the volume of the actual
metric `conformalMetric g ρ` is the original volume with density `ρ`. The surface
factor is `ρ`, not `ρ²` or `sqrt ρ`: the actual component determinant scales by
`ρ²`, so positivity makes its square-root density scale by `ρ`.

The candidate weighted measure is identified by its actual chart restrictions.
The weight is genuinely measurable because `ρ` is smooth. Native restriction
commutes with withDensity on the measurable chart source, and the proved
canonical localization gives the original chart measure. Test by measurable
nonnegative functions: native weighted integration and the actual chart
integration formula put both sides over the same canonical planar volume.
The product integrand is measurable, and the actual conformal density formula
identifies the literal weights. Measure extensionality and the proved global
uniqueness then give the desired identity.

No volume-change law, global inverse-chart or chart-density measurability,
finite volume, s-finiteness, nonempty/connectedness, orientation, or replacement
MeasureSpace/metric instance is assumed. Source: standard conformal Riemannian
calculus underlying the geometric L2 realization. The exponential family uses
`ρ = exp(2*t*φ)`; the corresponding scalar L2 weight is `sqrt ρ`. This measure
identity is not a spectral or Bochner-integrability assertion.
-/

public section

open Bundle Set MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M]

/-- The actual positive conformal factor is the density of the new surface volume. -/
theorem riemannianVolume_conformalMetric (g : SmoothMetric M) (ρ : M → ℝ)
    (hρ : ContMDiff model 𝓘(ℝ, ℝ) ∞ ρ) (hρpos : ∀ x, 0 < ρ x) :
    riemannianVolume (conformalMetric g ρ hρ hρpos) =
      (riemannianVolume g).withDensity (fun x ↦ ENNReal.ofReal (ρ x)) := by
  have hw : Measurable (fun x ↦ ENNReal.ofReal (ρ x)) :=
    hρ.continuous.measurable.ennreal_ofReal
  refine (existsUnique_riemannianVolume (conformalMetric g ρ hρ hρpos)).unique
    (Classical.choose_spec (existsUnique_riemannianVolume
      (conformalMetric g ρ hρ hρpos)).exists) ?_
  intro p
  have hloc : (riemannianVolume g).restrict (extChartAt model p).source =
      metricChartVolume g p :=
    (Classical.choose_spec (existsUnique_riemannianVolume g).exists) p
  rw [restrict_withDensity (isOpen_extChartAt_source (I := model) p).measurableSet, hloc]
  apply Measure.ext_of_lintegral _
  intro f hf
  rw [lintegral_withDensity_eq_lintegral_mul _ hw hf,
    lintegral_metricChartVolume g p _ (hw.mul hf),
    lintegral_metricChartVolume (conformalMetric g ρ hρ hρpos) p f hf]
  apply lintegral_congr
  intro z
  rw [metricDensity_conformalMetric, ENNReal.ofReal_mul (hρpos _).le]
  simp only [Pi.mul_apply]
  ac_rfl

end CriticalPoint
