module

public import CriticalPoint.Geometry.MetricChartVolume
public import CriticalPoint.Geometry.MetricDensityTransition
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Actual chart measures agree on genuine overlaps

For the given smooth metric and the surface's Borel structure, the actual
chart measures at `p` and `q` have equal restrictions to the intersection of
their actual chart sources. No orientation, Jacobian sign, compactness,
normal-coordinate assumption, supplied measure, or compatibility premise is used.

Test the restricted measures on a Borel set `S` and put
`W = S ∩ (sourcep ∩ sourceq)`. Its coordinate image `A = chartp '' W` is Borel:
the true inverse on targetp is measurable, subtype inclusion is a measurable
embedding, and the partial-inverse laws identify the relevant preimage.
The actual transition `ψ = chartq ∘ chartp.symm` is C-infinity at every point
of `A`, is injective there, and maps `A` exactly onto `chartq '' W`.

Apply the native finite-dimensional Jacobian change-of-variables formula to
canonical planar volume and the actual Frechet derivative. The proved density
transition law and `LinearMap.det_toMatrix` identify its absolute-determinant
weight with actual densityp. The exact chart-measure coordinate formula then
proves equality. The native Jacobian theorem supplies its measurable-restriction
and map/comap guards from the proved hypotheses; global measurability outside
the actual domains is neither needed nor assumed.

Source: coordinate invariance of Riemannian volume, the genuine overlap step
needed for Gu–Yau's geometric integration. This is a gluing prerequisite, not a
global Riemannian measure, total-finiteness result, or spectral realization.
-/

public section

open Bundle Set MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]

omit [IsManifold model ∞ M] in
private lemma chartImage_measurable (p : M) {S : Set M} (hS : MeasurableSet S)
    (hSp : S ⊆ (extChartAt model p).source) :
    MeasurableSet ((extChartAt model p) '' S) := by
  let U : Set Plane := (extChartAt model p).target
  have hi : Measurable (fun z : U ↦ (extChartAt model p).symm z) :=
    (continuousOn_extChartAt_symm (I := model) p).domRestrict.measurable
  have he : MeasurableEmbedding (Subtype.val : U → Plane) :=
    MeasurableEmbedding.subtype_coe (isOpen_extChartAt_target (I := model) p).measurableSet
  have hpre : MeasurableSet ((Subtype.val : U → Plane) ⁻¹'
      ((extChartAt model p).symm ⁻¹' S)) := hi hS
  have himg := he.measurableSet_preimage.mp hpre
  rw [(extChartAt model p).image_eq_target_inter_inv_preimage hSp]
  simpa only [Subtype.range_coe, inter_comm] using himg

omit [MeasurableSpace M] [BorelSpace M] in
private lemma transition_contDiffAt (p q : M) {x : Plane}
    (hx : x ∈ (extChartAt model p).target)
    (hq : (extChartAt model p).symm x ∈ (extChartAt model q).source) :
    ContDiffAt ℝ ∞ ((extChartAt model q) ∘ (extChartAt model p).symm) x := by
  have hc := contDiffWithinAt_ext_coord_change (I := model) (n := ∞) q p ⟨hx, hq⟩
  simpa only [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] using hc

omit [MeasurableSpace M] [BorelSpace M] in
private lemma transition_density (g : SmoothMetric M) (p q : M) {x : Plane}
    (hx : x ∈ (extChartAt model p).target)
    (hq : (extChartAt model p).symm x ∈ (extChartAt model q).source) :
    ENNReal.ofReal (metricDensity g p x) =
      ENNReal.ofReal |(fderiv ℝ ((extChartAt model q) ∘ (extChartAt model p).symm) x).det| *
        ENNReal.ofReal (metricDensity g q (((extChartAt model q) ∘
          (extChartAt model p).symm) x)) := by
  have hρ : metricDensity g p x =
      |(fderiv ℝ ((extChartAt model q) ∘ (extChartAt model p).symm) x).det| *
        metricDensity g q (((extChartAt model q) ∘ (extChartAt model p).symm) x) := by
    simpa only [LinearMap.det_toMatrix] using metricDensity_transition g p q hx hq
  rw [hρ, ENNReal.ofReal_mul (abs_nonneg _)]

/-- The actual chart measures agree when restricted to their actual source overlap. -/
theorem metricChartVolume_restrict_overlap (g : SmoothMetric M) (p q : M) :
    (metricChartVolume g p).restrict
        ((extChartAt model p).source ∩ (extChartAt model q).source) =
      (metricChartVolume g q).restrict
        ((extChartAt model p).source ∩ (extChartAt model q).source) := by
  apply Measure.ext
  intro S hS
  rw [Measure.restrict_apply hS, Measure.restrict_apply hS]
  let W : Set M := S ∩ ((extChartAt model p).source ∩ (extChartAt model q).source)
  have hW : MeasurableSet W := hS.inter
    ((isOpen_extChartAt_source (I := model) p).measurableSet.inter
      (isOpen_extChartAt_source (I := model) q).measurableSet)
  have hWp : W ⊆ (extChartAt model p).source := fun _ hx ↦ hx.2.1
  have hWq : W ⊆ (extChartAt model q).source := fun _ hx ↦ hx.2.2
  let A : Set Plane := (extChartAt model p) '' W
  let ψ : Plane → Plane := (extChartAt model q) ∘ (extChartAt model p).symm
  have hA : MeasurableSet A := chartImage_measurable p hW hWp
  have hAoverlap : ∀ x ∈ A, x ∈ (extChartAt model p).target ∧
      (extChartAt model p).symm x ∈ (extChartAt model q).source := by
    rintro x ⟨y, hy, rfl⟩
    refine ⟨(extChartAt model p).map_source (hWp hy), ?_⟩
    simpa only [(extChartAt model p).left_inv (hWp hy)] using hWq hy
  have hderiv : ∀ x ∈ A, HasFDerivWithinAt ψ (fderiv ℝ ψ x) A x := by
    intro x hx
    exact ((transition_contDiffAt p q (hAoverlap x hx).1 (hAoverlap x hx).2).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hinj : InjOn ψ A := by
    intro x hx y hy hxy
    apply (extChartAt model p).symm.injOn (hAoverlap x hx).1 (hAoverlap y hy).1
    exact (extChartAt model q).injOn (hAoverlap x hx).2 (hAoverlap y hy).2 hxy
  have hImage : ψ '' A = (extChartAt model q) '' W := by
    change ψ '' ((extChartAt model p) '' W) = _
    rw [Set.image_image]
    apply Set.EqOn.image_eq
    intro y hy
    change (extChartAt model q) ((extChartAt model p).symm ((extChartAt model p) y)) =
      (extChartAt model q) y
    rw [(extChartAt model p).left_inv (hWp hy)]
  have hJac := lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (volume : Measure Plane) hA hderiv hinj (fun z ↦ ENNReal.ofReal (metricDensity g q z))
  change metricChartVolume g p W = metricChartVolume g q W
  rw [metricChartVolume_apply g p hW, metricChartVolume_apply g q hW,
    inter_eq_left.mpr hWp, inter_eq_left.mpr hWq]
  change (∫⁻ z in A, ENNReal.ofReal (metricDensity g p z) ∂(volume : Measure Plane)) = _
  rw [← hImage, hJac]
  exact setLIntegral_congr_fun hA fun x hx ↦
    transition_density g p q (hAoverlap x hx).1 (hAoverlap x hx).2

end CriticalPoint
