module

public import CriticalPoint.Geometry.Surface
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Target propositions from Gu–Yau, Theorems 1.1 and 1.2

This module records the statements used by the proofs of the main theorems.
For a fixed smooth metric, `RigidityStatement` is exactly the implication in
Theorem 1.1, including Morse eigenfunctions, regular zero values, diverging
eigenvalues, and a common finite bound on the critical sets.
`GrowthStatement` is the pointwise conclusion in Theorem 1.2, uniform over
all nonzero eigenfunctions with eigenvalue above a threshold.

The final assertions concern nonempty compact connected Hausdorff smooth
surfaces; genericity additionally requires the C-infinity topology on the
space of smooth metrics. The global results are proved by `metric_has_rigidity`
in `Asymptotics.Rigidity` and `generic_growth` in `Asymptotics.GenericGrowth`.
`Set.encard` handles both finite and infinite critical sets correctly.

Source: `critical-points.pdf`, Theorems 1.1 and 1.2, pp. 1–2.
-/

@[expose] public section

open Bundle Filter
open scoped Manifold ContDiff

namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

/-- The sequence hypothesized in Theorem 1.1, with no extra positivity
assumption on its initial eigenvalues. -/
def HasBoundedCriticalSequence : Prop :=
  ∃ (N : ℕ) (u : ℕ → M → ℝ) (lam : ℕ → ℝ),
    Tendsto lam atTop atTop ∧
    ∀ j, IsEigenfunction (u j) (lam j) ∧ IsMorse (u j) ∧
      ZeroIsRegular (u j) ∧ (criticalSet (u j)).encard ≤ N

/-- The implication asserted by Theorem 1.1 for a fixed metric. -/
def RigidityStatement : Prop :=
  HasBoundedCriticalSequence (M := M) → HasLocalKillingField (M := M)

/-- The uniform eigenvalue threshold asserted for each generic metric
in Theorem 1.2. -/
def GrowthStatement : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∃ L : ℝ, ∀ (u : M → ℝ) (lam : ℝ),
    IsEigenfunction u lam → L ≤ lam → (N : ℕ∞) < (criticalSet u).encard

end CriticalPoint
