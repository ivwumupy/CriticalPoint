module

public import CriticalPoint.Geometry.EndomorphismCoordinates
public import CriticalPoint.Geometry.ChartScalarLocalization
public import CriticalPoint.Spectral.TracefreeFieldData
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap

/-!
# Measurable coordinates of actual tangent endomorphisms

Chart measurability of an endomorphism section implies measurability of its raw
canonical coordinates on the true chart target. Multiplication by a continuous
scalar cutoff, localized by the existing zero-extension convention, then gives
an everywhere measurable plane field. No smoothness of the section is required.

The inverse chart maps its target into the Hom trivialization's base set.
Compose this measurable map with the supplied local section coordinates, then
extend the scalar-weighted field by zero on the complement of the open target.
These are the measurable-coordinate inputs for the Lp estimates of the singular
auxiliary tensor in the extension of Gu–Yau §3–4.
-/

public section
open Bundle ContinuousLinearMap MeasureTheory Set
open scoped Manifold ContDiff Topology
noncomputable section
namespace CriticalPoint

local instance tensorCoordinateEndNormed : NormedAddCommGroup (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance tensorCoordinateEndSpace : NormedSpace ℝ (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]

/-- Chart-measurable sections have measurable actual coordinates on the chart target. -/
theorem measurable_endomorphismCoordinate_on_target (p : M)
    (A : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (hA : SectionChartMeasurable (F := Plane →L[ℝ] Plane) A) :
    Measurable (fun z : (extChartAt model p).target ↦ endomorphismCoordinate p A z) := by
  let e := trivializationAt (Plane →L[ℝ] Plane)
    (fun x : M ↦ TangentSpace model x →L[ℝ] TangentSpace model x) p
  have hx (z : (extChartAt model p).target) : (extChartAt model p).symm z ∈ e.baseSet := by
    simpa only [e, hom_trivializationAt_baseSet, TangentBundle.trivializationAt_baseSet,
      extChartAt_source, mem_inter_iff, and_self] using (extChartAt model p).map_target z.property
  let j : (extChartAt model p).target → e.baseSet :=
    fun z ↦ ⟨(extChartAt model p).symm z, hx z⟩
  have hj : Measurable j :=
    (continuousOn_extChartAt_symm (I := model) p).domRestrict.measurable.subtype_mk
  exact (hA p).comp hj

omit [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] in
private theorem scalarLocalization_on_target (p : M) (f : M → ℝ) {z : Plane}
    (hz : z ∈ (extChartAt model p).target) :
    chartScalarLocalization p f z = f ((extChartAt model p).symm z) := by
  dsimp only [chartScalarLocalization]
  exact Subtype.val_injective.extend_apply _ _ ⟨z, hz⟩

omit [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] in
private theorem scalarLocalization_off_target (p : M) (f : M → ℝ) {z : Plane}
    (hz : z ∉ (extChartAt model p).target) : chartScalarLocalization p f z = 0 := by
  dsimp only [chartScalarLocalization]
  refine Function.extend_apply' _ _ _ ?_
  rintro ⟨y, hy⟩
  exact hz (hy ▸ y.property)

/-- Scalar-cutoff localization of a chart-measurable endomorphism is measurable
on the entire native coordinate plane, using the literal localization convention. -/
theorem measurable_localized_endomorphismCoordinate (p : M)
    (χ : M → ℝ) (hχ : Continuous χ)
    (A : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (hA : SectionChartMeasurable (F := Plane →L[ℝ] Plane) A) :
    Measurable (fun z ↦ chartScalarLocalization p χ z • endomorphismCoordinate p A z) := by
  let U := (extChartAt model p).target
  have hU : MeasurableSet U := (isOpen_extChartAt_target (I := model) p).measurableSet
  let F : U → (Plane →L[ℝ] Plane) := fun z ↦ χ ((extChartAt model p).symm z) •
    endomorphismCoordinate p A z
  have hi : Continuous (fun z : U ↦ (extChartAt model p).symm z) :=
    (continuousOn_extChartAt_symm (I := model) p).domRestrict
  have hF : Measurable F := (hχ.comp hi).measurable.smul
    (measurable_endomorphismCoordinate_on_target p A hA)
  have hext := (MeasurableEmbedding.subtype_coe hU).measurable_extend hF
    (measurable_const (a := (0 : Plane →L[ℝ] Plane)))
  convert hext using 1
  funext z
  by_cases hz : z ∈ U
  · rw [scalarLocalization_on_target p χ hz]
    exact (Subtype.val_injective.extend_apply F (fun _ : Plane ↦ (0 : Plane →L[ℝ] Plane)) ⟨z, hz⟩).symm
  · rw [scalarLocalization_off_target p χ hz]
    have he : Function.extend Subtype.val F (fun _ : Plane ↦ (0 : Plane →L[ℝ] Plane)) z = 0 := by
      refine Function.extend_apply' _ _ _ ?_
      rintro ⟨y, hy⟩
      exact hz (hy ▸ y.property)
    rw [he]
    ext w
    simp

end CriticalPoint
