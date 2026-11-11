module

public import CriticalPoint.Geometry.Surface
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Data.Fintype.EquivFin

/-!
# A finite smooth partition subordinate to the actual surface charts

Every compact Hausdorff smooth surface has finitely many globally smooth,
nonnegative scalar functions summing pointwise to one. Each has compact
support contained in the source of one of the original canonical extended
charts. The statement keeps the given topology and manifold structure and
requires no metric, measure, or nonempty-surface hypothesis.

The native smooth bump covering is applied to the neighborhoods consisting
of the actual canonical chart sources. Compactness supplies sigma compactness.
The covering's locally finite, nonempty bump supports make its whole index
type finite via `SmoothBumpCovering.fintype`. Its actual smooth partition of
unity retains subordination. Reindexing by `Fintype.equivFin` gives the promised
`Fin n` family, with the finite sum transported from the native finsum.
Compactness makes the closed topological supports compact. If the surface is
empty then the covering's center map forces its index type to be empty;
no arbitrary point is inserted.

This standard partition is a localization prerequisite for the global
divergence and metric Sobolev arguments in Gu–Yau. It does not assert those
analytic transfers. Existence, smoothness, and subordination are supplied by
the native manifold partition-of-unity construction, not by input data.
-/

open Set Function
open scoped Manifold ContDiff BigOperators

namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [CompactSpace M] [T2Space M]

public theorem exists_finite_chart_partition :
    ∃ (n : ℕ) (p : Fin n → M) (χ : Fin n → M → ℝ),
      (∀ i, ContMDiff model 𝓘(ℝ, ℝ) ∞ (χ i)) ∧
      (∀ i x, 0 ≤ χ i x) ∧ (∀ i, HasCompactSupport (χ i)) ∧
      (∀ i, tsupport (χ i) ⊆ (extChartAt model (p i)).source) ∧
      ∀ x, ∑ i, χ i x = 1 := by
  classical
  obtain ⟨ι, fs, hsub⟩ := SmoothBumpCovering.exists_isSubordinate model
    (s := (Set.univ : Set M)) (U := fun x : M ↦ (extChartAt model x).source)
    isClosed_univ (fun x _ ↦ extChartAt_source_mem_nhds (I := model) x)
  let : Fintype ι := fs.fintype
  let ρ := fs.toSmoothPartitionOfUnity
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, fun i ↦ fs.c (e i), fun i ↦ ρ (e i), ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (ρ (e i)).contMDiff
  · intro i x
    exact ρ.nonneg (e i) x
  · intro i
    exact HasCompactSupport.of_compactSpace _
  · intro i
    exact hsub.toSmoothPartitionOfUnity (e i)
  · intro x
    calc
      (∑ i : Fin (Fintype.card ι), ρ (e i) x) = ∑ j : ι, ρ j x :=
        e.sum_comp (fun j ↦ ρ j x)
      _ = 1 := by
        simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ x)

end CriticalPoint
