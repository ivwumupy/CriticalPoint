module

public import CriticalPoint.Geometry.ChartScalarLocalization
public import Mathlib.Topology.Algebra.Support

/-!
# One fixed compact support for all localized scalar products

Fix an actual chart and a scalar weight χ whose compact closed support lies
inside its true source. Its chart image K is compact, stays inside the true
target, and contains the closed support of the actual chart localization of
χ*f for EVERY function f. K is fixed before f is quantified: the containing
compact set never depends on f. No regularity of χ beyond the two
support hypotheses, and no smoothness, continuity, measurability or support
hypothesis on f, is required.

This is a purely topological fact on the original charted space. The chart is
continuous on its true source, so it maps the compact support of χ to compact
K. Only the target plane's Hausdorff topology is used to make K closed. The
literal subtype-zero-extension has its actual inverse-chart value on the true
target and vanishes outside it. A nonzero product there implies χ(inverse z)
is nonzero; the guarded target right-inverse then puts z in K. Closedness
passes the resulting function-support inclusion to topological support.
There is no outside-source injectivity argument or new manifold metric,
compactness, Hausdorffness, measure, nonempty or smooth-manifold assumption.

Source: the fixed-support topological ingredient of Gu–Yau's metric Sobolev
localization in §4. A genuine finite chart partition can fix a finite family
of such K independently of all f. This file does not prove a Sobolev estimate,
norm comparison, Poincaré inequality or global compactness theorem.
-/

open Set Function
open scoped Manifold Topology

noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]

private theorem fixedSupport_on_target (p : M) (f : M → ℝ) {z : Plane}
    (hz : z ∈ (extChartAt model p).target) :
    chartScalarLocalization p f z = f ((extChartAt model p).symm z) := by
  dsimp only [chartScalarLocalization]
  exact Subtype.val_injective.extend_apply _ _ ⟨z, hz⟩

private theorem fixedSupport_off_target (p : M) (f : M → ℝ) {z : Plane}
    (hz : z ∉ (extChartAt model p).target) : chartScalarLocalization p f z = 0 := by
  dsimp only [chartScalarLocalization]
  refine Function.extend_apply' _ _ _ ?_
  rintro ⟨y, hy⟩
  exact hz (hy ▸ y.property)

/-- The chart image of the fixed weight's support is one compact set containing
the true closed supports of ALL scalar localizations of weighted products. -/
public theorem chartScalarLocalization_fixedSupport (p : M) (χ : M → ℝ)
    (hcompact : HasCompactSupport χ)
    (hsource : tsupport χ ⊆ (extChartAt model p).source) :
    let K : Set Plane := (extChartAt model p) '' tsupport χ
    IsCompact K ∧ K ⊆ (extChartAt model p).target ∧
      ∀ f : M → ℝ, tsupport (chartScalarLocalization p (fun x ↦ χ x * f x)) ⊆ K := by
  dsimp only
  have hK : IsCompact ((extChartAt model p) '' tsupport χ) :=
    (hcompact : IsCompact (tsupport χ)).image_of_continuousOn
      ((continuousOn_extChartAt (I := model) p).mono hsource)
  refine ⟨hK, ?_, ?_⟩
  · rintro z ⟨x, hx, rfl⟩
    exact (extChartAt model p).map_source (hsource hx)
  · intro f
    change closure (support (chartScalarLocalization p (fun x ↦ χ x * f x))) ⊆ _
    apply closure_minimal ?_ hK.isClosed
    intro z hz
    change chartScalarLocalization p (fun x ↦ χ x * f x) z ≠ 0 at hz
    have hzTarget : z ∈ (extChartAt model p).target := by
      by_contra hnot
      exact hz (fixedSupport_off_target p _ hnot)
    rw [fixedSupport_on_target p _ hzTarget] at hz
    refine ⟨(extChartAt model p).symm z, ?_, (extChartAt model p).right_inv hzTarget⟩
    exact subset_tsupport χ (mul_ne_zero_iff.mp hz).1

end CriticalPoint
