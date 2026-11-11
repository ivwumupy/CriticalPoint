module

public import CriticalPoint.Geometry.RiemannianVolume

/-!
# The actual Riemannian volume has null singletons

The chosen Riemannian volume on the actual compact Hausdorff smooth Borel
surface gives every singleton measure zero. Mathlib's canonical Prop is
`NullSingletonClass`; the older name `NoAtoms` is its deprecated alias. Only
this singleton-null property is registered as an instance. No topology,
metric, MeasureSpace data, or stronger general atom-splitting property is added.

For each given point, its actual chart source contains its Borel singleton.
The proved restriction of the chosen global measure and the genuine Borel
chart-volume formula identify the singleton's mass with the actual density
integral on its singleton coordinate image. Canonical planar Haar volume gives
that image measure zero, so the density integral vanishes. No global chart
measurability, absolute-continuity premise, density bound, or finite-total-mass
hypothesis is used. The point is a universal argument, not a globally chosen
point, so empty surfaces are retained.

Source: the standard zero-volume singleton fact needed for finite Morse
critical-set excision in Gu–Yau's surface integrals. The original Morse metric
is not changed; weighted residues, limiting boundaries, and a divergence theorem
are separate results.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set
open scoped Manifold ContDiff Topology

noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M]

/-- The actual chosen Riemannian volume gives every singleton measure zero. -/
theorem noAtoms_riemannianVolume (g : SmoothMetric M) :
    NullSingletonClass (riemannianVolume g) := by
  refine ⟨fun x ↦ ?_⟩
  have hXS : ({x} : Set M) ⊆ (extChartAt model x).source :=
    singleton_subset_iff.mpr (mem_extChartAt_source (I := model) x)
  have hloc : (riemannianVolume g).restrict (extChartAt model x).source =
      metricChartVolume g x :=
    (Classical.choose_spec (existsUnique_riemannianVolume g).exists) x
  have hvalue : (riemannianVolume g) {x} = metricChartVolume g x {x} := by
    simpa only [Measure.restrict_apply (measurableSet_singleton x), inter_eq_left.mpr hXS] using
      congrArg (fun μ : Measure M ↦ μ {x}) hloc
  rw [hvalue, metricChartVolume_apply g x (measurableSet_singleton x),
    inter_eq_left.mpr hXS, image_singleton]
  exact setLIntegral_measure_zero _ _ (measure_singleton _)

attribute [instance] noAtoms_riemannianVolume

end CriticalPoint
