module

public import CriticalPoint.RevisedStatements
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Topology.IsLocalHomeomorph

/-! A compact Euclidean translation quotient has a full lattice of periods,
as used in Proposition 5.6 of Gu–Yau. -/

@[expose] public section

open Set
open scoped Manifold ContDiff

namespace CriticalPoint

/-- Local injectivity at the origin isolates zero in the group of periods. -/
theorem discreteTopology_translation_periods {M : Type*} [TopologicalSpace M]
    (Γ : Submodule ℤ Plane) {p : Plane → M} (hp : IsLocalHomeomorph p)
    (hfiber : ∀ z w, p z = p w ↔ z - w ∈ Γ) : DiscreteTopology Γ := by
    obtain ⟨U, hU, hzero, hinj⟩ := hp.isLocallyInjective (0 : Plane)
    apply discreteTopology_iff_isOpen_singleton_zero.mpr
    have hopen : IsOpen ((fun x : Γ ↦ (x : Plane)) ⁻¹' U) :=
      hU.preimage continuous_subtype_val
    convert hopen using 1
    ext x
    constructor
    · rintro (rfl : x = 0)
      exact hzero
    · intro hx
      have heq : p x = p 0 := (hfiber x 0).mpr (by simp)
      exact Set.mem_singleton_iff.mpr (Subtype.ext (hinj hx hzero heq))
/-- A surjective local homeomorphism from the Euclidean plane onto a compact
space with translation fibers has a discrete, full-rank group of periods. -/
theorem translation_isZLattice_of_compact {M : Type*} [TopologicalSpace M] [CompactSpace M]
    (Γ : Submodule ℤ Plane) {p : Plane → M} (hp : IsLocalHomeomorph p)
    (hs : Function.Surjective p) (hfiber : ∀ z w, p z = p w ↔ z - w ∈ Γ) :
    ∃ _ : DiscreteTopology Γ, IsZLattice ℝ Γ := by
  let hdiscrete := discreteTopology_translation_periods Γ hp hfiber
  refine ⟨hdiscrete, ⟨?_⟩⟩
  let W := Submodule.span ℝ (Γ : Set Plane)
  change W = ⊤
  by_contra hW
  have hn : Wᗮ ≠ ⊥ := fun h ↦ hW (Submodule.orthogonal_eq_bot_iff.mp h)
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  let L := innerSL ℝ v
  have hL (γ : Plane) (hγ : γ ∈ Γ) : L γ = 0 := by
    rw [innerSL_apply_apply]
    exact Submodule.inner_left_of_mem_orthogonal (Submodule.subset_span hγ) hv
  classical
  let F : M → ℝ := fun x ↦ L (hs x).choose
  have hF (z : Plane) : F (p z) = L z := by
    have hγ := (hfiber (hs (p z)).choose z).mp (hs (p z)).choose_spec
    have hz := hL _ hγ
    rwa [map_sub, sub_eq_zero] at hz
  have hc : Continuous F :=
    (hp.isOpenMap.isQuotientMap hp.continuous hs).continuous_iff.mpr
      (by simpa only [Function.comp_def, hF] using L.continuous)
  have hsurj : Function.Surjective F := by
    intro t
    have hLv : L v ≠ 0 := (real_inner_self_pos.mpr hv0).ne'
    refine ⟨p ((t / L v) • v), ?_⟩
    rw [hF, map_smul, smul_eq_mul, div_mul_cancel₀ _ hLv]
  exact noncompact_univ ℝ (hsurj.range_eq ▸ isCompact_range hc)

end CriticalPoint
