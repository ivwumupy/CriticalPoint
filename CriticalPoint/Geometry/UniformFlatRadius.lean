module

public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic

/-! A uniform radius for recentering flat coordinate charts on a compact surface. -/

public section
open Set Metric
open scoped Topology
namespace CriticalPoint

/-- A compact space covered by coordinate charts admits a common positive
radius for closed balls centered at the coordinates of each point. -/
theorem exists_uniform_chart_radius {M E ι : Type*} [TopologicalSpace M] [CompactSpace M]
    [PseudoMetricSpace E] (c : ι → OpenPartialHomeomorph M E)
    (hcover : ∀ x : M, ∃ i, x ∈ (c i).source) :
    ∃ r : ℝ, 0 < r ∧ ∀ x : M, ∃ i, x ∈ (c i).source ∧ closedBall (c i x) r ⊆ (c i).target := by
  classical
  cases isEmpty_or_nonempty M with
  | inl h => exact ⟨1, zero_lt_one, isEmptyElim⟩
  | inr h =>
    choose i hi using hcover
    choose δ hδ hball using fun x ↦ Metric.mem_nhds_iff.mp
      ((c (i x)).open_target.mem_nhds ((c (i x)).map_source (hi x)))
    let U (x : M) := (c (i x)).source ∩ c (i x) ⁻¹' ball (c (i x) x) (δ x / 2)
    have hopen (x : M) : IsOpen (U x) := (c (i x)).isOpen_inter_preimage isOpen_ball
    have hmem (x : M) : x ∈ U x := ⟨hi x, mem_ball_self (half_pos (hδ x))⟩
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hopen fun x _ ↦
      mem_iUnion.mpr ⟨x, hmem x⟩
    have hit (x : M) : ∃ y ∈ s, x ∈ U y := by
      simpa only [mem_iUnion, exists_prop] using hs (mem_univ x)
    obtain ⟨a, ha, _⟩ := hit (Classical.choice h)
    let r := s.inf' ⟨a, ha⟩ (fun y ↦ δ y / 2)
    have hr : 0 < r := (Finset.lt_inf'_iff _).mpr fun y _ ↦ half_pos (hδ y)
    refine ⟨r, hr, fun x ↦ ?_⟩
    obtain ⟨y, hy, hxy⟩ := hit x
    refine ⟨i y, hxy.1, fun z hz ↦ hball y ?_⟩
    have hbound : r ≤ δ y / 2 := Finset.inf'_le _ hy
    have hdist : dist (c (i y) x) (c (i y) y) < δ y / 2 := hxy.2
    have hz' : dist z (c (i y) x) ≤ r := hz
    exact lt_of_le_of_lt (dist_triangle _ (c (i y) x) _) (by linarith)

end CriticalPoint
