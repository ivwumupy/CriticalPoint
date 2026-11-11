module

public import CriticalPoint.Genericity.PointwiseInvariantDensity
public import CriticalPoint.Geometry.CurvatureInvariantTopology
import CriticalPoint.Genericity.InvariantCriterion
import CriticalPoint.Geometry.KillingCurvature
import CriticalPoint.Geometry.KillingLaplacianInvariant
import CriticalPoint.Geometry.GaussianCurvatureSmoothness

/-!
# Generic absence of local Killing fields

On a nonempty compact connected Hausdorff smooth real surface, smooth metrics
with no nonzero local Killing field form a residual set in the actual compact-open
C∞ metric topology. Each curvature, Laplacian, and Killing equation uses exactly
the Riemannian bundle induced by its metric.

Compactness and the second countability of the model plane give a countable dense
set of surface points. At each such point, joint injectivity of the actual
covectors `dK` and `d(ΔK)` is an open dense condition on smooth metrics, by the
proved finite-jet continuity and supported conformal perturbation theorems.
Intersect these conditions using the countable intersection property of the
residual filter. For every resulting metric, its good locus contains the chosen
dense set. Actual local Killing fields annihilate `K`; the neighborhood germ of
this equality and Laplacian commutation show they also annihilate `ΔK`. The
proved dense invariant criterion then forces every such field to vanish.

Source: Beig–Chruściel–Schoen, *KIDs are non-generic*, Theorem 3.1 and the opening
of §4, used by Gu–Yau, `critical-points.pdf`, p. 2. This proves the no-local-Killing
genericity input of the generic growth reduction without a supplied genericity
hypothesis. No Baire-space instance for the metric space is needed to establish
membership in the residual filter.
-/

public section

open Bundle Filter TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [CompactSpace M] [T2Space M]

/-- Smooth metrics with no nontrivial local Killing field form a residual set
in the actual compact-open C∞ topology on a nonempty compact connected
Hausdorff smooth real surface. -/
theorem generic_no_local_killing [ConnectedSpace M] :
    {g : SmoothMetric M | MetricHasNoLocalKillingField g} ∈ residual (SmoothMetric M) := by
  let : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact Plane M
  obtain ⟨D, hDcountable, hDdense⟩ := TopologicalSpace.exists_countable_dense M
  let Good : SmoothMetric M → M → Prop := fun g p ↦
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    Function.Injective (fun v : TangentSpace model p ↦
      (mvfderiv model (gaussianCurvature (M := M)) p v,
        mvfderiv model (laplacian (gaussianCurvature (M := M))) p v))
  have hpoint (p : M) : ∀ᶠ g in residual (SmoothMetric M), Good g p :=
    residual_of_dense_open (isOpen_independent_curvature_differentials p)
      (dense_independent_curvature_differentials p)
  have hall : ∀ᶠ g in residual (SmoothMetric M), ∀ p ∈ D, Good g p :=
    (eventually_countable_ball hDcountable).mpr (fun p _ ↦ hpoint p)
  filter_upwards [hall] with g hg
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  change ¬ HasLocalKillingField (M := M)
  apply no_localKilling_of_dense_invariant_differentials
    (gaussianCurvature (M := M)) (laplacian (gaussianCurvature (M := M)))
  · intro U X hU hX x hx
    exact mvfderiv_gaussianCurvature_of_isKillingOn X hU hX hx
  · intro U X hU hX x hx
    apply mvfderiv_laplacian_eq_zero_of_isKillingOn
      (gaussianCurvature (M := M)) gaussianCurvature_contMDiff X hU hX hx
    filter_upwards [hU.mem_nhds hx] with y hy
    exact mvfderiv_gaussianCurvature_of_isKillingOn X hU hX hy
  · exact hDdense.mono (fun p hp ↦ hg p hp)

end CriticalPoint
