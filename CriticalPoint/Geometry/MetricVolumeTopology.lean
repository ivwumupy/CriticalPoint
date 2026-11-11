module

public import CriticalPoint.Geometry.MetricVolumeRatio
public import Mathlib.Topology.ContinuousMap.Compact
import CriticalPoint.Geometry.MetricComponentSmoothness
import Mathlib.Topology.CompactOpen

/-!
# Uniform continuity of the actual metric volume ratio

For a fixed smooth metric `g` on the original compact smooth surface, the actual
volume ratio `metricVolumeRatio g h` varies continuously with `h` as an element
of `C(M, ℝ)`. The domain carries exactly `smoothMetricTopology`, induced by the
actual coordinate jets. The codomain carries Mathlib's continuous-map topology,
which on the compact surface is the topology of its genuine supremum norm.
Thus the resulting neighborhoods control the ratio simultaneously at every
point. This topology statement needs no additional measure or separation
hypotheses, and applies in particular to the compact Hausdorff Borel surface
on which `MetricVolumeRatio` identifies the actual Riemannian volumes.

The zeroth coordinate jets vary continuously for uniform convergence on compact
chart subsets. Every point of a chart target has a compact neighborhood still
inside that target. Joint evaluation is continuous there, since the component
of each actual smooth metric is continuous in the spatial variable. Evaluating
the zeroth multilinear derivative recovers the actual scalar component.
The two-by-two determinant and square root give joint continuity of the chart
density. The fixed positive denominator and the chart-independence formula
then give joint continuity of the actual ratio on metrics times the manifold.
Currying gives continuity into the compact-open topology, which is the uniform
topology on this compact domain. All three intermediate facts are private.

Source: the C-infinity metric topology and Uhlenbeck genericity input to
Gu–Yau, `critical-points.pdf`, p. 2, Theorem 1.2. This supporting lemma supplies
uniform volume comparison for the Dirichlet-form and resolvent continuity
arguments, for arbitrary actual smooth metric perturbations.
-/

public section

open Bundle Set Filter
open scoped Manifold ContDiff Topology UniformConvergence

noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

private theorem continuousAt_metricComponent_pair (p : M) (i j : Fin 2)
    (g : SmoothMetric M) {z : Plane} (hz : z ∈ (extChartAt model p).target) :
    ContinuousAt (fun a : SmoothMetric M × Plane ↦ metricComponent a.1 p i j a.2)
      (g, z) := by
  have hJ : Continuous (metricJets (M := M)) := continuous_induced_dom
  have hC : Continuous (fun h : SmoothMetric M ↦ metricJets h p i j 0) :=
    (continuous_apply 0).comp ((continuous_apply j).comp
      ((continuous_apply i).comp ((continuous_apply p).comp hJ)))
  obtain ⟨K, hKz, hKt, hKc⟩ := local_compact_nhds
    ((isOpen_extChartAt_target (I := model) p).mem_nhds hz)
  have hK : ∃ K ∈ chartCompacts p, K ∈ 𝓝 z := ⟨K, ⟨hKc, hKt⟩, hKz⟩
  have hcont : ContinuousAt
      (UniformOnFun.toFun (chartCompacts p) (metricJets g p i j 0)) z :=
    ((metricComponent_contDiffOn g p i j).contDiffAt
      ((isOpen_extChartAt_target (I := model) p).mem_nhds hz)).continuousAt_iteratedFDeriv
      (by simp)
  have hev := (UniformOnFun.continuousAt_eval₂ hK hcont).comp (x := (g, z))
    ((hC.continuousAt.comp continuousAt_fst).prodMk continuousAt_snd)
  change ContinuousAt
    (fun a : SmoothMetric M × Plane ↦ iteratedFDeriv ℝ 0 (metricComponent a.1 p i j) a.2)
    (g, z) at hev
  simpa only [iteratedFDeriv_zero_apply] using hev.eval_const (0 : Fin 0 → Plane)

private theorem continuousAt_metricDensity_pair (p : M) (g : SmoothMetric M)
    {z : Plane} (hz : z ∈ (extChartAt model p).target) :
    ContinuousAt (fun a : SmoothMetric M × Plane ↦ metricDensity a.1 p a.2)
      (g, z) := by
  simp only [metricDensity, Matrix.det_fin_two, Matrix.of_apply]
  exact (((continuousAt_metricComponent_pair p 0 0 g hz).mul
    (continuousAt_metricComponent_pair p 1 1 g hz)).sub
    ((continuousAt_metricComponent_pair p 0 1 g hz).mul
      (continuousAt_metricComponent_pair p 1 0 g hz))).sqrt

private theorem continuous_metricVolumeRatio_pair (g : SmoothMetric M) :
    Continuous (fun a : SmoothMetric M × M ↦ metricVolumeRatio g a.1 a.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨h, x⟩
  have hz := mem_extChartAt_target (I := model) x
  have hc : ContinuousAt (fun a : SmoothMetric M × M ↦ (extChartAt model x) a.2)
      (h, x) :=
    (continuousAt_extChartAt (I := model) x).comp (x := (h, x)) continuousAt_snd
  have hnum := (continuousAt_metricDensity_pair x h hz).comp (x := (h, x))
    (continuousAt_fst.prodMk hc)
  have hden := ((metricDensity_pos_and_contDiffOn g x).2.continuousOn.continuousAt
    ((isOpen_extChartAt_target (I := model) x).mem_nhds hz)).comp (x := (h, x)) hc
  have hr : ContinuousAt (fun a : SmoothMetric M × M ↦
      metricDensity a.1 x ((extChartAt model x) a.2) /
        metricDensity g x ((extChartAt model x) a.2)) (h, x) :=
    hnum.div hden ((metricDensity_pos_and_contDiffOn g x).1 _ hz).ne'
  apply hr.congr_of_eventuallyEq
  have hs : ∀ᶠ a : SmoothMetric M × M in 𝓝 (h, x),
      a.2 ∈ (extChartAt model x).source :=
    continuousAt_snd.preimage_mem_nhds
      ((isOpen_extChartAt_source (I := model) x).mem_nhds (mem_extChartAt_source x))
  filter_upwards [hs] with a ha
  simpa only [(extChartAt model x).left_inv ha] using
    metricVolumeRatio_eq_chart g a.1 x ((extChartAt model x).map_source ha)

/-- The actual volume ratio varies continuously in the supremum norm under
arbitrary smooth-metric perturbations in the original C-infinity topology. -/
theorem continuous_metricVolumeRatio [CompactSpace M] (g : SmoothMetric M) :
    Continuous (fun h : SmoothMetric M ↦
      (⟨metricVolumeRatio g h, (contMDiff_metricVolumeRatio g h).continuous⟩ : C(M, ℝ))) := by
  exact ContinuousMap.continuous_of_continuous_uncurry _ (continuous_metricVolumeRatio_pair g)

end CriticalPoint
