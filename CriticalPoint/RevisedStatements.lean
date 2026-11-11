module

public import CriticalPoint.Defs
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Algebra.Module.ZLattice.Basic

/-! Statements of Theorems 1.1–1.3 of Gu–Yau, `critical-points-v3.pdf`. -/

@[expose] public section
open Bundle Filter Set
open scoped Manifold ContDiff

namespace CriticalPoint

abbrev TwoSphere := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]

/-- A covering smooth atlas whose transition Jacobians have positive determinant. -/
def SurfaceOrientable (M : Type*) [TopologicalSpace M] [ChartedSpace Plane M] : Prop :=
  ∃ A : Set (OpenPartialHomeomorph M Plane), A ⊆ IsManifold.maximalAtlas model ∞ M ∧
    (∀ p : M, ∃ c ∈ A, p ∈ c.source) ∧
    ∀ c ∈ A, ∀ d ∈ A, ∀ p ∈ c.source ∩ d.source,
      0 < (fderiv ℝ (d ∘ c.symm) (c p)).toLinearMap.det

def HasGlobalKillingField [RiemannianBundle (TangentSpace model : M → Type _)]
    [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] : Prop :=
  ∃ X : ∀ x : M, TangentSpace model x, IsKillingOn X univ ∧ ∃ x, X x ≠ 0

/-- A common finite bound allows degenerate and nodal critical points. -/
def HasFiniteCriticalSequence (g : SmoothMetric M) : Prop :=
  letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  ∃ (N : ℕ) (u : ℕ → M → ℝ) (lam : ℕ → ℝ), Tendsto lam atTop atTop ∧
    ∀ j, IsEigenfunction (u j) (lam j) ∧ (criticalSet (u j)).encard ≤ N

/-- Divergence past each finite count, also when some critical sets are infinite. -/
def CriticalCountsDiverge (g : SmoothMetric M) : Prop :=
  letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  ∀ (u : ℕ → M → ℝ) (lam : ℕ → ℝ), Tendsto lam atTop atTop →
    (∀ j, IsEigenfunction (u j) (lam j)) →
      ∀ N : ℕ, ∀ᶠ j in atTop, (N : ℕ∞) < (criticalSet (u j)).encard

def IsSphereSurface (M : Type*) [TopologicalSpace M] [ChartedSpace Plane M] : Prop :=
  Nonempty (Diffeomorph model model M TwoSphere ∞)

def IsTorusSurface (M : Type*) [TopologicalSpace M] [ChartedSpace Plane M] : Prop :=
  Nonempty (Diffeomorph model ((𝓡 1).prod (𝓡 1)) M (Circle × Circle) ∞)

/-- Quotient presentation of the metric in Theorem 1.3. The surjective local
diffeomorphism has precisely the lattice cosets as fibers and pulls the metric
back to the stated form on the Euclidean plane. -/
def HasTorusMetricPresentation (g : SmoothMetric M) : Prop :=
  ∃ (Γ : Submodule ℤ Plane) (_ : DiscreteTopology Γ) (_ : IsZLattice ℝ Γ)
    (q : ℝ → ℝ) (p : Plane → M),
    ContDiff ℝ ∞ q ∧ (∀ x, 0 < q x) ∧
    (∀ γ ∈ Γ, ∀ x : ℝ, q (x + γ 0) = q x) ∧
    Function.Surjective p ∧ IsLocalDiffeomorph model model ∞ p ∧
    (∀ z w, p z = p w ↔ z - w ∈ Γ) ∧
    ∀ z a b : Plane,
      let D := mfderiv model model p z
      let ι := (NormedSpace.fromTangentSpace z).symm
      g.inner (p z) (D (ι a)) (D (ι b)) = q (z 0) * inner ℝ a b

end CriticalPoint
