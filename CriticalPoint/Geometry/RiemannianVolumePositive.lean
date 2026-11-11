module

public import CriticalPoint.Geometry.RiemannianVolume
public import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Full support of the actual Riemannian volume

The canonical Riemannian measure of a compact Hausdorff smooth Borel surface
is positive on every nonempty open set. This is proved for the actual metric
and its actual coordinate densities, not assumed as a measure property.

Choose a point of the open set and intersect with its actual chart source.
The true chart image is nonempty and open in the plane, hence has positive
canonical planar volume. The genuine metric density is positive there and
continuous on the actual chart target. If the original open set were null,
monotonicity and the proved canonical chart restriction would make the actual
chart integral zero. Restricted-set integration would force the positive
density to vanish almost everywhere on this positive-volume image, a
contradiction. Only target-local density measurability is used.

The result is a proved Prop instance for the explicit `riemannianVolume g`.
It installs no MeasureSpace or new metric and needs no additional nonempty,
connectedness, orientation or finite-volume hypothesis. In particular the
empty surface is allowed. Native open-positive-measure results then give
uniqueness of continuous representatives under almost-everywhere equality.
Finiteness, positive real norm-square integrals and spectral realization are
separate results. Source: the standard positivity argument for Riemannian
volume, using the actual positive density and proved chart localization.
-/

public section

open Bundle Set MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M]

/-- The actual global Riemannian measure gives every nonempty open set positive measure. -/
@[instance] theorem isOpenPosMeasure_riemannianVolume (g : SmoothMetric M) :
    (riemannianVolume g).IsOpenPosMeasure := by
  refine ⟨?_⟩
  intro V hV hVne hVzero
  obtain ⟨p, hp⟩ := hVne
  let W : Set M := V ∩ (extChartAt model p).source
  have hW : IsOpen W := hV.inter (isOpen_extChartAt_source (I := model) p)
  have hWS : W ⊆ (extChartAt model p).source := inter_subset_right
  have hWne : W.Nonempty := ⟨p, hp, mem_extChartAt_source p⟩
  let A : Set Plane := (extChartAt model p) '' W
  have hAU : A ⊆ (extChartAt model p).target := by
    rintro z ⟨y, hy, rfl⟩
    exact (extChartAt model p).map_source (hWS hy)
  have hA : IsOpen A := by
    change IsOpen ((extChartAt model p) '' W)
    rw [(extChartAt model p).image_eq_target_inter_inv_preimage hWS]
    exact (continuousOn_extChartAt_symm (I := model) p).isOpen_inter_preimage
      (isOpen_extChartAt_target (I := model) p) hW
  have hvol : 0 < (volume : Measure Plane) A :=
    hA.measure_pos (volume : Measure Plane) (hWne.image _)
  have hw : ContinuousOn (fun z ↦ ENNReal.ofReal (metricDensity g p z)) A :=
    ENNReal.continuous_ofReal.comp_continuousOn
      ((metricDensity_pos_and_contDiffOn g p).2.continuousOn.mono hAU)
  have hloc : (riemannianVolume g).restrict (extChartAt model p).source =
      metricChartVolume g p :=
    (Classical.choose_spec (existsUnique_riemannianVolume g).exists) p
  have hzero : metricChartVolume g p W = 0 := by
    rw [← hloc, Measure.restrict_apply hW.measurableSet, inter_eq_left.mpr hWS]
    exact measure_mono_null (inter_subset_left : W ⊆ V) hVzero
  rw [metricChartVolume_apply g p hW.measurableSet, inter_eq_left.mpr hWS] at hzero
  have hae : ∀ᵐ z ∂(volume : Measure Plane), z ∈ A →
      ENNReal.ofReal (metricDensity g p z) = 0 :=
    (setLIntegral_eq_zero_iff' hA.measurableSet (hw.aemeasurable hA.measurableSet)).mp hzero
  have hnull : ∀ᵐ z ∂(volume : Measure Plane), z ∉ A := by
    filter_upwards [hae] with z hz hzA
    exact (ENNReal.ofReal_pos.mpr
      ((metricDensity_pos_and_contDiffOn g p).1 z (hAU hzA))).ne' (hz hzA)
  have hA0 : (volume : Measure Plane) A = 0 := by
    simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hnull
  exact hvol.ne' hA0

end CriticalPoint
