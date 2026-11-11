module

public import CriticalPoint.Geometry.RiemannianVolume
import CriticalPoint.Geometry.MetricChartVolumeFinite

/-!
# Finite actual Riemannian volume on a compact surface

The chosen Riemannian volume of a compact Hausdorff smooth Borel surface has
finite total mass. The measure, metric, measurable structure, and charts are
the caller's actual data. Neither local finiteness nor a finite atlas measure
is assumed, and no whole chart is asserted to have finite volume.

At each point, target openness supplies a smaller positive-radius canonical
planar closed ball. Its inverse-chart image is compact, is contained in the
actual chart source, and is a neighborhood by continuity and the chart's
actual left-inverse law. Compact chart finiteness and the proved localization
of the chosen global measure make that neighborhood's global measure finite.
This proves local finiteness. Native compact induction, with its empty case
and finite-union measure bound, then proves finite total mass.

Only the resulting finite-measure Prop theorem is registered as an instance;
no topology, metric, or MeasureSpace data is installed. No point is selected
outside a pointwise argument, so empty surfaces remain included. Source: the
standard compact Riemannian-volume fact needed for Gu–Yau's surface integrals.
Positivity, integral transport, divergence, and the paper's final theorems are
separate results.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Metric
open scoped Manifold ContDiff Topology

noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]

private theorem compact_chart_neighborhood (x : M) :
    ∃ K : Set M, IsCompact K ∧ K ⊆ (extChartAt model x).source ∧ K ∈ 𝓝 x := by
  let z : Plane := extChartAt model x x
  obtain ⟨ε, hε, hεT⟩ := Metric.isOpen_iff.mp
    (isOpen_extChartAt_target (I := model) x) z (mem_extChartAt_target (I := model) x)
  let r : ℝ := ε / 2
  have hr : 0 < r := half_pos hε
  have hBT : closedBall z r ⊆ (extChartAt model x).target :=
    (closedBall_subset_ball (show r < ε from half_lt_self hε)).trans hεT
  let K : Set M := (extChartAt model x).symm '' closedBall z r
  have hK : IsCompact K := (isCompact_closedBall z r).image_of_continuousOn
    ((continuousOn_extChartAt_symm (I := model) x).mono hBT)
  have hKS : K ⊆ (extChartAt model x).source := by
    rintro y ⟨w, hw, rfl⟩
    exact (extChartAt model x).map_target (hBT hw)
  refine ⟨K, hK, hKS, ?_⟩
  have hpre : (extChartAt model x) ⁻¹' closedBall z r ∈ 𝓝 x :=
    (continuousAt_extChartAt (I := model) x).preimage_mem_nhds (closedBall_mem_nhds z hr)
  filter_upwards [extChartAt_source_mem_nhds (I := model) x, hpre] with y hyS hyB
  exact ⟨extChartAt model x y, hyB, (extChartAt model x).left_inv hyS⟩

variable [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M]

/-- The actual chosen Riemannian volume of a compact Hausdorff smooth Borel
surface is a finite measure. -/
theorem isFiniteMeasure_riemannianVolume (g : SmoothMetric M) :
    IsFiniteMeasure (riemannianVolume g) := by
  let : IsLocallyFiniteMeasure (riemannianVolume g) := by
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨K, hK, hKS, hKN⟩ := compact_chart_neighborhood x
    refine ⟨K, hKN, ?_⟩
    have hloc : (riemannianVolume g).restrict (extChartAt model x).source =
        metricChartVolume g x :=
      (Classical.choose_spec (existsUnique_riemannianVolume g).exists) x
    have hvalue : (riemannianVolume g) K = metricChartVolume g x K := by
      simpa only [Measure.restrict_apply hK.measurableSet, inter_eq_left.mpr hKS] using
        congrArg (fun μ : Measure M ↦ μ K) hloc
    rw [hvalue]
    exact metricChartVolume_lt_top_of_isCompact g x hK hKS
  exact CompactSpace.isFiniteMeasure

attribute [instance] isFiniteMeasure_riemannianVolume

end CriticalPoint
