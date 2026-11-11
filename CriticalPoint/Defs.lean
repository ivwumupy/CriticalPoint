module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries

/-!
# Definitions for the Gu–Yau main theorem statements

This module collects the surface geometry and C-infinity metric topology used
in Theorems 1.1 and 1.2, using only Mathlib imports. Both the production proofs
and the comparator challenge use these definitions.

The surface is modeled on the real Euclidean plane, hence has no boundary.
A smooth metric is a positive definite bilinear form on its tangent bundle.
The gradient is metric duality, the Hessian is its Levi-Civita derivative,
and the Laplacian is its trace with sign convention `-laplacian u = lam * u`.
Morse critical points have invertible Hessians. Zero regularity is surjectivity
of the differential at zeros. A local Killing field is smooth on an open set,
nonzero somewhere there, and has skew symmetric covariant derivative.
All dependent constructions use the same Riemannian bundle instance.

For the metric topology, pull back the metric to each chosen smooth chart and
take every finite derivative of its scalar components. The induced topology is
uniform convergence of these jets on compact subsets inside each chart target:
the usual compact-open C-infinity topology. Values outside chart targets do
not affect this topology. Compactness, connectedness and separation assumptions
belong to the eventual theorems, not to these definitions.

Source: Gu–Yau, `critical-points.pdf`, Theorems 1.1–1.2, pp. 1–2 and §5.3.
The definitions were previously in `Geometry.Surface` and
`Geometry.MetricTopology`; those import paths continue to re-export them.
-/

@[expose] public section

open Bundle Filter
open scoped Manifold ContDiff UniformConvergence

noncomputable section
namespace CriticalPoint
/-- The model vector space of a real surface. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)
/-- The boundaryless real two-dimensional manifold model. -/
abbrev model := 𝓘(ℝ, Plane)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]
/-- A smooth Riemannian metric on the tangent bundle. -/
abbrev SmoothMetric (M : Type*) [TopologicalSpace M] [ChartedSpace Plane M]
    [IsManifold model ∞ M] :=
  ContMDiffRiemannianMetric model ∞ Plane (TangentSpace model : M → Type _)

variable [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

-- The Levi-Civita definition needs the C1 instance supplied by a smooth metric.
local instance : IsContMDiffRiemannianBundle model 1 Plane
    (fun x : M ↦ TangentSpace model x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

/-- The Riemannian gradient, defined by musical duality. -/
def gradient (u : M → ℝ) (x : M) : TangentSpace model x :=
  (InnerProductSpace.toDual ℝ (TangentSpace model x)).symm
    (mfderiv model 𝓘(ℝ, ℝ) u x)

/-- The Hessian as an endomorphism of the tangent space. -/
def hessian (u : M → ℝ) (x : M) :
    TangentSpace model x →L[ℝ] TangentSpace model x :=
  CovariantDerivative.leviCivitaConnection model M (gradient u) x

/-- The Laplace–Beltrami operator with the div-grad sign convention. -/
def laplacian (u : M → ℝ) (x : M) : ℝ :=
  LinearMap.trace ℝ (TangentSpace model x) (hessian u x).toLinearMap

/-- A nonzero smooth real eigenfunction of minus the Laplacian. -/
def IsEigenfunction (u : M → ℝ) (lam : ℝ) : Prop :=
  ContMDiff model 𝓘(ℝ, ℝ) ∞ u ∧ u ≠ 0 ∧
    ∀ x, -laplacian u x = lam * u x

/-- Critical points are zeros of the actual manifold derivative. -/
def criticalSet (u : M → ℝ) : Set M := {x | mfderiv model 𝓘(ℝ, ℝ) u x = 0}

/-- All critical points of the smooth function are nondegenerate. -/
def IsMorse (u : M → ℝ) : Prop :=
  ContMDiff model 𝓘(ℝ, ℝ) ∞ u ∧
    ∀ x ∈ criticalSet u, Function.Bijective (hessian u x)

/-- Zero is a regular value in the usual differential-topological sense. -/
def ZeroIsRegular (u : M → ℝ) : Prop :=
  ∀ x, u x = 0 → Function.Surjective (mfderiv model 𝓘(ℝ, ℝ) u x)

/-- The local Killing equation, including local smoothness. -/
def IsKillingOn (X : ∀ x : M, TangentSpace model x) (U : Set M) : Prop :=
  ContMDiffOn model model.tangent ∞ (fun x ↦ (X x : TangentBundle model M)) U ∧
    ∀ x ∈ U, ∀ v w : TangentSpace model x,
      inner ℝ (CovariantDerivative.leviCivitaConnection model M X x v) w +
      inner ℝ v (CovariantDerivative.leviCivitaConnection model M X x w) = 0

/-- There is a Killing field nonzero somewhere on a nonempty open set. -/
def HasLocalKillingField : Prop :=
  ∃ (U : Set M) (X : ∀ x : M, TangentSpace model x),
    IsOpen U ∧ IsKillingOn X U ∧ ∃ x ∈ U, X x ≠ 0

/-- Pull back the metric to a chart and take its coordinate components.
Only points in the chart target are used in the topology below. -/
def metricComponent (g : SmoothMetric M) (p : M) (i j : Fin 2) (x : Plane) : ℝ :=
  let chart := extChartAt model p
  let dx := mfderiv model model chart.symm x
  g.inner (chart.symm x)
    (dx ((NormedSpace.fromTangentSpace x).symm (EuclideanSpace.single i 1)))
    (dx ((NormedSpace.fromTangentSpace x).symm (EuclideanSpace.single j 1)))

/-- Compact subsets contained in a chart target. -/
def chartCompacts (p : M) : Set (Set Plane) :=
  {K | IsCompact K ∧ K ⊆ (extChartAt model p).target}

/-- All finite derivatives of the metric components, with the topology of
uniform convergence on compact subsets inside each chart. -/
def metricJets (g : SmoothMetric M) :
    ∀ (p : M) (_i _j : Fin 2) (n : ℕ),
      UniformOnFun Plane (Plane [×n]→L[ℝ] ℝ) (chartCompacts p) :=
  fun p i j n ↦ UniformOnFun.ofFun (chartCompacts p)
    (iteratedFDeriv ℝ n (metricComponent g p i j))

/-- The usual C-infinity topology: uniform convergence of every finite
coordinate derivative on compact subsets of chart domains. -/
instance smoothMetricTopology : TopologicalSpace (SmoothMetric M) :=
  TopologicalSpace.induced metricJets inferInstance

end CriticalPoint
