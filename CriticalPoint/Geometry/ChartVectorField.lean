module

public import CriticalPoint.Geometry.MetricDensity
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Topology.Algebra.Support

/-!
# Genuine smooth compact densitized chart fields

For an actual smooth metric g and globally smooth tangent section X, assume the
actual g-norm of X has compact closed support contained in the true source of
the chart at p. Its density-weighted canonical tangent coordinates, extended by
zero from the actual target, are globally smooth and compactly supported in the
plane. Their closed support remains INSIDE the target, not merely pointwise
zero outside it. This is the support statement needed for derivatives off target.

The public field is a literal native subtype zero extension and requires no
regularity of X to define. On target it uses the actual metric density and the
actual tangent-trivialization continuousLinearMapAt, not an isometry. The
inverse chart and density are never asserted smooth outside the target.

Native section-trivialization smoothness, true inverse-chart smoothness and
actual density smoothness give the target-subtype field smoothness. The compact
image of the actual norm-support, already inside the target, bounds its support.
Native compact-support zero extension then supplies all three conclusions.
Only canonical planar Hausdorffness is needed; no extra T2, compactness or Borel
assumption is imposed on M. Every metric/norm term uses the explicit g bundle.

Source: the standard densitized-coordinate-field ingredient of Riemannian
integration by parts in the Gu–Yau surface argument. The global divergence
identity and critical-point boundary limits are separate obligations.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open Bundle FiberBundle Function Set TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

/-- The actual densitized coordinate field, genuinely zero-extended from the target. -/
def densitizedChartField (g : SmoothMetric M) (p : M)
    (X : ∀ x : M, TangentSpace model x) : Plane → Plane :=
  let _ : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let U : Opens Plane := ⟨(extChartAt model p).target, isOpen_extChartAt_target p⟩
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  Subtype.val.extend (fun z : U ↦ metricDensity g p z •
    τ.continuousLinearMapAt ℝ ((extChartAt model p).symm z)
      (X ((extChartAt model p).symm z))) 0

/-- Genuine chart-supported sections give smooth compact plane fields with closed
support still contained in the actual chart target. -/
theorem densitizedChartField_contDiff_hasCompactSupport (g : SmoothMetric M) (p : M)
    (X : ∀ x : M, TangentSpace model x)
    (hX : ContMDiff model model.tangent ∞ (fun x ↦ (X x : TangentBundle model M))) :
    let _ : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    HasCompactSupport (fun x : M ↦ ‖X x‖) →
      tsupport (fun x : M ↦ ‖X x‖) ⊆ (extChartAt model p).source →
        ContDiff ℝ ∞ (densitizedChartField g p X) ∧
          HasCompactSupport (densitizedChartField g p X) ∧
            tsupport (densitizedChartField g p X) ⊆ (extChartAt model p).target := by
  let _ : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  intro hsupp hsource
  let e := extChartAt model p
  let U : Opens Plane := ⟨e.target, isOpen_extChartAt_target p⟩
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  let H : U → Plane := fun z ↦ metricDensity g p z •
    τ.continuousLinearMapAt ℝ (e.symm z) (X (e.symm z))
  have hbase : e.source ⊆ τ.baseSet := by
    intro y hy
    simpa only [e, τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hy
  have hopen : IsOpen e.source := by
    simpa only [e, extChartAt_source] using (chartAt Plane p).open_source
  have hcoord : ContMDiffOn model model ∞
      (fun y : M ↦ (τ (TotalSpace.mk' Plane y (X y))).2) e.source :=
    (τ.contMDiffOn_section_iff (IB := model) hopen hbase).mp hX.contMDiffOn
  have hlin : ContMDiffOn model model ∞
      (fun y : M ↦ τ.continuousLinearMapAt ℝ y (X y)) e.source := by
    apply hcoord.congr
    intro y hy
    exact τ.continuousLinearMapAt_apply_of_mem ℝ (hbase hy) (X y)
  have hρ : ContMDiffOn model 𝓘(ℝ, ℝ) ∞ (metricDensity g p) e.target :=
    contMDiffOn_iff_contDiffOn.mpr (metricDensity_pos_and_contDiffOn g p).2
  have hraw : ContMDiffOn model model ∞
      (fun z : Plane ↦ metricDensity g p z •
        τ.continuousLinearMapAt ℝ (e.symm z) (X (e.symm z))) e.target :=
    hρ.smul (hlin.comp (contMDiffOn_extChartAt_symm (I := model) (n := ∞) p)
      (fun _ hz ↦ e.map_target hz))
  have hH : ContMDiff model model ∞ H := by
    intro z
    exact contMDiffAt_subtype_iff.mpr (hraw.contMDiffAt (U.isOpen.mem_nhds z.property))
  let K : Set M := tsupport (fun x : M ↦ ‖X x‖)
  let : CompactSpace K := isCompact_iff_compactSpace.mp hsupp
  let j : K → U := fun x ↦ ⟨e x, e.map_source (hsource x.property)⟩
  have hj : Continuous j := by
    apply Continuous.subtype_mk
    exact ((continuousOn_extChartAt (I := model) p).mono hsource).domRestrict
  have hHsupp : HasCompactSupport H := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_range hj)
    intro z hz
    have hne : X (e.symm z) ≠ 0 := by
      intro hzero
      exact hz (by simp only [H, hzero, map_zero, smul_zero])
    have hxK : e.symm z ∈ K :=
      subset_tsupport (fun x : M ↦ ‖X x‖) (norm_ne_zero_iff.mpr hne)
    refine ⟨⟨e.symm z, hxK⟩, ?_⟩
    apply Subtype.ext
    exact e.right_inv z.property
  change ContDiff ℝ ∞ (Subtype.val.extend H 0) ∧
    HasCompactSupport (Subtype.val.extend H 0) ∧
      tsupport (Subtype.val.extend H 0) ⊆ e.target
  exact ⟨contMDiff_iff_contDiff.mp (hH.extend_zero hHsupp),
    hHsupp.extend_zero continuous_subtype_val,
    (hHsupp.tsupport_extend_zero_subset continuous_subtype_val).trans
      (Subtype.coe_image_subset _ _)⟩

end CriticalPoint
