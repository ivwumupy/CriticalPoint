module

public import CriticalPoint.Geometry.ChartScalarExtension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# A compactly supported scalar with prescribed differential

On a Hausdorff smooth surface, every continuous tangent covector at a point is
the differential of a globally smooth scalar that vanishes there and has compact
closed support inside the true source of the chart centered at that point.
No metric, measure, compactness of the surface, or orientation is required.

The centered continuous linear coordinate has the prescribed differential because
the actual extended chart has identity manifold derivative at its center. A
native bump supported in a closed ball inside the true chart target preserves
this local germ. The chart-zero-extension theorem then supplies global smoothness
and compact closed support in the true source. All derivative identifications
use the original tangent-space topology and module structures, not a metric
normalization or an assumed globally defined smooth chart inverse.

Source role: the local scalar construction used to realize supported invariant
jets in Beig–Chruściel–Schoen, §3, Theorem 3.1, as needed for Gu–Yau,
`critical-points.pdf`, Theorem 1.2. Higher Laplacian jets and metric genericity
remain separate results.
-/

@[expose] public section

open Set Filter Metric
open scoped Manifold ContDiff Topology

noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

private theorem centered_coordinate_differential (p : M)
    (a : TangentSpace model p →L[ℝ] ℝ) :
    mvfderiv model (fun x : M ↦ a (extChartAt model p x - extChartAt model p p)) p = a := by
  let A : Plane →L[ℝ] ℝ := a
  let l : Plane → ℝ := fun z ↦ A (z - extChartAt model p p)
  have hl : HasFDerivAt l A (extChartAt model p p) := by
    simpa only [l, map_sub] using
      (A.hasFDerivAt (x := extChartAt model p p)).sub_const (A (extChartAt model p p))
  have hc : MDifferentiableAt model model (extChartAt model p) p :=
    mdifferentiableAt_extChartAt (mem_chart_source Plane p)
  change mvfderiv model (l ∘ extChartAt model p) p = a
  rw [mvfderiv_comp p hl.differentiableAt.mdifferentiableAt hc,
    mvfderiv_eq_fderiv, hl.fderiv, mfderiv_extChartAt_self]
  rfl

variable [T2Space M]

/-- Realize any actual tangent covector by a globally smooth scalar with compact
closed support inside the true source of the chart centered at the given point. -/
theorem exists_chartSupported_scalar_prescribed_differential (p : M)
    (a : TangentSpace model p →L[ℝ] ℝ) :
    ∃ u : M → ℝ, ContMDiff model 𝓘(ℝ, ℝ) ∞ u ∧ HasCompactSupport u ∧
      tsupport u ⊆ (extChartAt model p).source ∧ u p = 0 ∧ mvfderiv model u p = a := by
  let e := extChartAt model p
  let A : Plane →L[ℝ] ℝ := a
  let l : Plane → ℝ := fun z ↦ A (z - e p)
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((isOpen_extChartAt_target (I := model) p).mem_nhds (mem_extChartAt_target p))
  let η : ContDiffBump (e p) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let φ : Plane → ℝ := fun z ↦ η z * l z
  have hl : ContDiff ℝ ∞ l := A.contDiff.comp (contDiff_id.sub contDiff_const)
  have hφ : ContDiff ℝ ∞ φ := η.contDiff.mul hl
  have hφK : HasCompactSupport φ := η.hasCompactSupport.mul_right
  have hφS : tsupport φ ⊆ e.target := by
    apply tsupport_mul_subset_left.trans
    rw [η.tsupport_eq]
    exact hball
  obtain ⟨hu, huK, huS⟩ :=
    contMDiff_hasCompactSupport_chartScalarExtension p φ hφ hφK hφS
  have heq : chartScalarExtension p φ =ᶠ[𝓝 p] l ∘ e := by
    have hη := η.eventuallyEq_one.comp_tendsto (continuousAt_extChartAt (I := model) p)
    filter_upwards [extChartAt_source_mem_nhds (I := model) p, hη] with x hx hxη
    change e.source.indicator (φ ∘ e) x = l (e x)
    rw [indicator_of_mem hx]
    change η (e x) * l (e x) = l (e x)
    change η (e x) = 1 at hxη
    rw [hxη, one_mul]
  refine ⟨chartScalarExtension p φ, hu, huK, huS, ?_, ?_⟩
  · have hp := heq.eq_of_nhds
    simpa only [Function.comp_apply, l, sub_self, map_zero] using hp
  · have hd := heq.mfderiv_eq (I := model) (I' := 𝓘(ℝ, ℝ))
    change mvfderiv model (chartScalarExtension p φ) p = a
    have hc := centered_coordinate_differential p a
    change mvfderiv model (l ∘ e) p = a at hc
    rw [mvfderiv, hd]
    change mvfderiv model (l ∘ e) p = a
    exact hc

end CriticalPoint
