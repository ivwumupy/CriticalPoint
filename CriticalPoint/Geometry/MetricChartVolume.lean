module

public import CriticalPoint.Geometry.MetricDensity
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Genuine Riemannian measure in one chart

The local chart measure uses the actual Borel structure on the surface, the
actual positive smooth coordinate density, and canonical Euclidean planar
volume. First restrict planar volume to the chart target and weight it by
`ENNReal.ofReal (metricDensity g p)`. Pull this measure to the target subtype
along its inclusion, then push it through the true inverse chart on that subtype.
No global extension or measurability of the inverse outside its target is used.

The principal formula evaluates this measure on every Borel set `S` by the
actual density integral over `chart '' (S ∩ chart.source)`. The inverse chart
on its target subtype is continuous, hence measurable. The subtype inclusion
is a measurable embedding because the target is open. Thus the native map and
comap evaluation theorems apply with their actual hypotheses: neither a
nonmeasurable pushforward's arbitrary Dirac branch nor a degenerate comap's zero
branch is used. The partial-inverse laws identify the coordinate integration set.
In particular, the complement of the chart source has measure zero; this is not
a claim that topological support lies inside the open source.

Source: standard local coordinate Riemannian volume, needed for Gu–Yau's
geometric integrals and spectral realization. The density and metric are not
supplied alternatives. This module does not glue a global measure, assert
cross-chart measure compatibility, or prove global finiteness or a spectral result.
-/

public section

open Bundle Set MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

/-- Actual density-weighted planar volume pushed through the true inverse chart
on its target subtype, with the surface's Borel measurable structure. -/
@[expose] noncomputable def metricChartVolume [MeasurableSpace M] [BorelSpace M]
    (g : SmoothMetric M) (p : M) : Measure M :=
  let U : Set Plane := (extChartAt model p).target
  let ν : Measure Plane := ((volume : Measure Plane).restrict U).withDensity
    (fun z ↦ ENNReal.ofReal (metricDensity g p z))
  (ν.comap (Subtype.val : U → Plane)).map
    (fun z : U ↦ (extChartAt model p).symm z)

variable [MeasurableSpace M] [BorelSpace M]

omit [IsManifold model ∞ M] in
private lemma inverseChartTarget_measurable (p : M) :
    Measurable (fun z : (extChartAt model p).target ↦ (extChartAt model p).symm z) :=
  (continuousOn_extChartAt_symm (I := model) p).domRestrict.measurable

omit [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] in
private lemma inverseChartTarget_preimage_image (p : M) (S : Set M) :
    (Subtype.val : (extChartAt model p).target → Plane) ''
        ((fun z : (extChartAt model p).target ↦ (extChartAt model p).symm z) ⁻¹' S) =
      (extChartAt model p) '' (S ∩ (extChartAt model p).source) := by
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨(extChartAt model p).symm u,
      ⟨hu, (extChartAt model p).map_target u.property⟩,
      (extChartAt model p).right_inv u.property⟩
  · rintro ⟨y, ⟨hyS, hyC⟩, rfl⟩
    refine ⟨⟨(extChartAt model p) y, (extChartAt model p).map_source hyC⟩, ?_, rfl⟩
    change (extChartAt model p).symm ((extChartAt model p) y) ∈ S
    simpa only [(extChartAt model p).left_inv hyC] using hyS

/-- The actual Borel chart measure is the genuine density integral on chart coordinates. -/
theorem metricChartVolume_apply (g : SmoothMetric M) (p : M) {S : Set M}
    (hS : MeasurableSet S) :
    metricChartVolume g p S =
      ∫⁻ z in (extChartAt model p) '' (S ∩ (extChartAt model p).source),
        ENNReal.ofReal (metricDensity g p z) ∂(volume : Measure Plane) := by
  let U : Set Plane := (extChartAt model p).target
  let f : U → M := fun z ↦ (extChartAt model p).symm z
  have hU : MeasurableSet U := (isOpen_extChartAt_target (I := model) p).measurableSet
  have hf : Measurable f := inverseChartTarget_measurable p
  have he : MeasurableEmbedding (Subtype.val : U → Plane) :=
    MeasurableEmbedding.subtype_coe hU
  let A : Set Plane := (Subtype.val : U → Plane) '' (f ⁻¹' S)
  have hA : MeasurableSet A := he.measurableSet_image.mpr (hf hS)
  have hAU : A ⊆ U := by
    rintro z ⟨u, _, rfl⟩
    exact u.property
  have hImage : A = (extChartAt model p) '' (S ∩ (extChartAt model p).source) :=
    inverseChartTarget_preimage_image p S
  change ((((volume : Measure Plane).restrict U).withDensity
      (fun z ↦ ENNReal.ofReal (metricDensity g p z))).comap
      (Subtype.val : U → Plane)).map f S = _
  rw [Measure.map_apply hf hS, he.comap_apply, withDensity_apply _ hA,
    Measure.restrict_restrict_of_subset hAU]
  exact congrArg (fun T : Set Plane ↦
    ∫⁻ z in T, ENNReal.ofReal (metricDensity g p z) ∂(volume : Measure Plane)) hImage

end CriticalPoint
