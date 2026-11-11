module

public import CriticalPoint.Defs
public import CriticalPoint.Statements

/-!
# The C-infinity topology and generic growth target

The coordinate components, chart compacts, finite metric jets and induced
C-infinity topology are defined in `CriticalPoint.Defs` and re-exported here.
The topology is uniform convergence of all finite coordinate derivatives on
compact subsets inside chart targets. This module assembles the metric-dependent
target predicates using those shared definitions.

`GenericGrowthStatement` states that metrics satisfying the precise uniform
critical-count conclusion of Theorem 1.2 form a residual set in this topology.
It is a target proposition; no genericity theorem is proved in this module.
The metric-dependent predicates install exactly the bundle structure belonging
to their metric argument.

Source: Gu–Yau, `critical-points.pdf`, definition of genericity and Theorem 1.2,
p. 2. The coordinate-jet construction supplies the standard topology invoked
there, rather than leaving it as an unspecified topology parameter.
-/

@[expose] public section

open Bundle Filter
open scoped Manifold ContDiff UniformConvergence

noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

/-- Fixed-metric growth, with the exact metric instance installed locally. -/
def MetricHasGrowth (g : SmoothMetric M) : Prop :=
  letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  GrowthStatement (M := M)

/-- The exact fixed-metric implication of Theorem 1.1. -/
def MetricHasRigidity (g : SmoothMetric M) : Prop :=
  letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  RigidityStatement (M := M)

/-- The regularity conclusion needed from Uhlenbeck's genericity theorem. -/
def MetricHasRegularEigenfunctions (g : SmoothMetric M) : Prop :=
  letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  ∀ (u : M → ℝ) (lam : ℝ), IsEigenfunction u lam → 0 < lam →
    IsMorse u ∧ ZeroIsRegular u

/-- Absence of any nontrivial local Killing field. -/
def MetricHasNoLocalKillingField (g : SmoothMetric M) : Prop :=
  letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  ¬ HasLocalKillingField (M := M)

/-- The residual-set conclusion of Theorem 1.2; this definition is a
proof target, not an assertion that it has been proved. -/
def GenericGrowthStatement (M : Type*) [TopologicalSpace M] [ChartedSpace Plane M]
    [IsManifold model ∞ M] : Prop :=
  {g : SmoothMetric M | MetricHasGrowth g} ∈ residual (SmoothMetric M)

end CriticalPoint
