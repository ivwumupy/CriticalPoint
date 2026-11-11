module

public import CriticalPoint.Geometry.Surface
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Topology.Sequences

/-!
# Finite exceptional sets for bounded critical-set sequences

Use actual critical sets and a common natural encard bound. The original compact
chart topology supplies second and first countability without any metric on M.
Finite enumeration/padding into Fin N and genuine finite-product sequential
compactness give a strict subsequence and a finite limiting range of at most N
points. Finite-coordinate convergence gives eventual containment in every open
superset of that range. Empty M is separate; N=0 uses the actual empty product.
No critical set is assumed nonempty. Padding may add harmless exceptional
points, so the range need not be the minimal set of critical-point limits.
This is the finite exceptional-set step in Gu–Yau §5, not an analytic bound,
local Killing-field construction, or the final rigidity theorem.
-/

public section

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]

private lemma criticalSet_fin_cover (u : M → ℝ) (N : ℕ) (x₀ : M)
    (hcard : (criticalSet u).encard ≤ N) :
    ∃ v : Fin N → M, criticalSet u ⊆ range v := by
  obtain ⟨m, e, he⟩ := (finite_of_encard_le_coe hcard).fin_embedding
  have hm : m ≤ N := by
    have hh := hcard
    rw [← he, e.injective.encard_range,
      ENat.card_eq_coe_fintype_card, Fintype.card_fin] at hh
    exact_mod_cast hh
  refine ⟨Function.extend (Fin.castLE hm) e (fun _ ↦ x₀), ?_⟩
  intro x hx
  rw [← he] at hx
  obtain ⟨i, rfl⟩ := hx
  exact ⟨Fin.castLE hm i, (Fin.castLE_injective hm).extend_apply e (fun _ ↦ x₀) i⟩

/-- A common finite bound on the actual critical sets yields a finite exceptional
set and a strict subsequence eventually contained in each of its open supersets. -/
theorem exists_subseq_eventually_criticalSet_subset [CompactSpace M]
    (u : ℕ → M → ℝ) (N : ℕ) (hcard : ∀ j, (criticalSet (u j)).encard ≤ N) :
    ∃ S : Set M, S.Finite ∧ S.encard ≤ N ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ U : Set M, IsOpen U → S ⊆ U →
          ∀ᶠ n in atTop, criticalSet (u (φ n)) ⊆ U := by
  classical
  obtain (hM | hM) := isEmpty_or_nonempty M
  · refine ⟨∅, finite_empty, by simp, id, strictMono_id, ?_⟩
    intro U _ _
    exact Eventually.of_forall fun _ x _ ↦ (hM.false x).elim
  let x₀ : M := Classical.choice hM
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact Plane M
  choose v hv using fun j ↦ criticalSet_fin_cover (u j) N x₀ (hcard j)
  obtain ⟨a, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq v
  have hScard : (range a).encard ≤ N := by
    simpa only [image_univ, encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
      using encard_image_le a (univ : Set (Fin N))
  refine ⟨range a, finite_range a, hScard, φ, hφ, ?_⟩
  intro U hU hSU
  have hi (i : Fin N) : ∀ᶠ n in atTop, v (φ n) i ∈ U :=
    ((tendsto_pi_nhds.mp hlim) i).eventually (hU.mem_nhds (hSU (mem_range_self i)))
  have hall : ∀ᶠ n in atTop, ∀ i : Fin N, v (φ n) i ∈ U := eventually_all.mpr hi
  filter_upwards [hall] with n hn
  intro x hx
  obtain ⟨i, rfl⟩ := hv (φ n) hx
  exact hn i

end CriticalPoint
