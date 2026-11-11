module

public import CriticalPoint.Geometry.Surface
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Topology.Algebra.Support

/-!
# Smooth compact scalar localization in an actual chart

A globally smooth real function with compact closed support inside the true
source of a surface chart gives a globally smooth compactly supported function
on the plane: compose with the inverse chart on its true target and extend by
zero outside it. The closed support of the result stays inside that target.
The definition itself requires no regularity or support hypothesis on the input.

The inverse chart is used only on its actual target. Its smoothness there gives
a smooth function on the open-target subtype. The compact original support
maps continuously into that subtype and contains the new function's support.
Native compact-support zero extension supplies smoothness and both support
conclusions. The target plane is Hausdorff; no Hausdorffness, compactness,
metric, measure, or nonemptiness hypothesis on the original surface is needed.

Source: the standard smooth chart-localization ingredient of the metric
Sobolev and compactness arguments in Gu–Yau, `critical-points.pdf`, §4.
A finite chart partition can supply the supported input functions. This module
does not assert a Riemannian measure, norm comparison, Sobolev estimate, or
Rellich compactness theorem.
-/

@[expose] public section

open Function Set TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

/-- Compose with the actual inverse chart on its true target, and extend by zero. -/
def chartScalarLocalization (p : M) (f : M → ℝ) : Plane → ℝ :=
  let U : Opens Plane := ⟨(extChartAt model p).target, isOpen_extChartAt_target p⟩
  Subtype.val.extend (fun z : U ↦ f ((extChartAt model p).symm z)) 0

/-- A genuinely chart-supported smooth scalar localizes to a smooth compact
plane function whose closed support remains inside the actual chart target. -/
theorem contDiff_hasCompactSupport_chartScalarLocalization (p : M) (f : M → ℝ)
    (hf : ContMDiff model 𝓘(ℝ, ℝ) ∞ f) (hcompact : HasCompactSupport f)
    (hsource : tsupport f ⊆ (extChartAt model p).source) :
    ContDiff ℝ ∞ (chartScalarLocalization p f) ∧
      HasCompactSupport (chartScalarLocalization p f) ∧
        tsupport (chartScalarLocalization p f) ⊆ (extChartAt model p).target := by
  let e := extChartAt model p
  let U : Opens Plane := ⟨e.target, isOpen_extChartAt_target p⟩
  let H : U → ℝ := fun z ↦ f (e.symm z)
  have hraw : ContMDiffOn model 𝓘(ℝ, ℝ) ∞ (fun z : Plane ↦ f (e.symm z)) e.target :=
    hf.contMDiffOn.comp (contMDiffOn_extChartAt_symm (I := model) (n := ∞) p)
      (fun _ hz ↦ e.map_target hz)
  have hH : ContMDiff model 𝓘(ℝ, ℝ) ∞ H := by
    intro z
    exact contMDiffAt_subtype_iff.mpr (hraw.contMDiffAt (U.isOpen.mem_nhds z.property))
  let K : Set M := tsupport f
  let : CompactSpace K := isCompact_iff_compactSpace.mp hcompact
  let j : K → U := fun x ↦ ⟨e x, e.map_source (hsource x.property)⟩
  have hj : Continuous j := by
    apply Continuous.subtype_mk
    exact ((continuousOn_extChartAt (I := model) p).mono hsource).domRestrict
  have hHcompact : HasCompactSupport H := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_range hj)
    intro z hz
    have hxK : e.symm z ∈ K := subset_tsupport f hz
    refine ⟨⟨e.symm z, hxK⟩, ?_⟩
    apply Subtype.ext
    exact e.right_inv z.property
  change ContDiff ℝ ∞ (Subtype.val.extend H 0) ∧
    HasCompactSupport (Subtype.val.extend H 0) ∧
      tsupport (Subtype.val.extend H 0) ⊆ e.target
  exact ⟨contMDiff_iff_contDiff.mp (hH.extend_zero hHcompact),
    hHcompact.extend_zero continuous_subtype_val,
    (hHcompact.tsupport_extend_zero_subset continuous_subtype_val).trans
      (Subtype.coe_image_subset _ _)⟩

end CriticalPoint
