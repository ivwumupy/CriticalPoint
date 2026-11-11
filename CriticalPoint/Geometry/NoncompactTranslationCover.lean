module

public import CriticalPoint.Geometry.CompactTranslationLattice
public import CriticalPoint.Geometry.RankOnePeriods
public import CriticalPoint.Geometry.LatticeTorusDiffeomorph
public import CriticalPoint.Geometry.CylinderTranslationCover
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! Translation covers of a proper open subset of a connected surface. -/

public section
noncomputable section
open Function Set Submodule
open scoped Manifold ContDiff Topology
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]

/-- Restricting the codomain of a local diffeomorphism to an open set containing
its image preserves its smooth local inverses. -/
theorem isLocalDiffeomorph_into_open (U : TopologicalSpace.Opens M) (q : Plane → U)
    (hp : IsLocalDiffeomorph model model ∞ (Subtype.val ∘ q)) :
    IsLocalDiffeomorph model model ∞ q := by
  intro z
  obtain ⟨Φ, hz, he⟩ := hp z
  let Ψ : PartialDiffeomorph model model Plane U ∞ :=
    { toFun := q
      invFun := fun y ↦ Φ.invFun y
      source := Φ.source
      target := Subtype.val ⁻¹' Φ.target
      map_source' := fun y hy ↦ by
        change (Subtype.val ∘ q) y ∈ Φ.target
        rw [he hy]
        exact Φ.map_source hy
      map_target' := fun _ hy ↦ Φ.map_target hy
      left_inv' := fun y hy ↦ by
        change Φ.invFun ((Subtype.val ∘ q) y) = y
        rw [he hy]
        exact Φ.left_inv hy
      right_inv' := fun y hy ↦ Subtype.ext ((he (Φ.map_target hy)).trans (Φ.right_inv hy))
      open_source := Φ.open_source
      open_target := Φ.open_target.preimage continuous_subtype_val
      contMDiffOn_toFun := fun y _ ↦ ((ContMDiffAt.subtypeVal_comp_iff U q y).mp
        ((hp y).contMDiffAt)).contMDiffWithinAt
      contMDiffOn_invFun := Φ.contMDiffOn_invFun.comp contMDiff_subtype_val.contMDiffOn
        (fun _ hy ↦ hy) }
  exact ⟨Ψ, hz, fun _ _ ↦ rfl⟩

/-- On a proper open regular locus a full lattice quotient would be compact,
making the locus both open and closed in the connected ambient surface. -/
theorem translation_periods_of_proper_open [T2Space M] [PreconnectedSpace M]
    (U : TopologicalSpace.Opens M) (hproper : (U : Set M) ≠ univ)
    (q : Plane → U) (hs : Surjective q) (hp : IsLocalDiffeomorph model model ∞ (Subtype.val ∘ q))
    (Γ : Submodule ℤ Plane) (hf : ∀ z w, (q z : M) = q w ↔ z - w ∈ Γ) :
    Γ = ⊥ ∨ ∃ a : Plane, a ≠ 0 ∧ Γ = ℤ ∙ a := by
  have hq := isLocalDiffeomorph_into_open U q hp
  have hqf (z w : Plane) : q z = q w ↔ z - w ∈ Γ := Subtype.ext_iff.trans (hf _ _)
  let : DiscreteTopology Γ := discreteTopology_translation_periods Γ hq.isLocalHomeomorph hqf
  apply period_eq_bot_or_span_singleton
  intro hfull
  let : IsZLattice ℝ Γ := ⟨hfull⟩
  obtain ⟨e⟩ := isTorusSurface_of_translation_lattice Γ hq hs hqf
  let : CompactSpace U := e.toHomeomorph.symm.compactSpace
  have hc : IsCompact (U : Set M) := isCompact_iff_compactSpace.mpr inferInstance
  exact hproper ((show IsClopen (U : Set M) from ⟨hc.isClosed, U.isOpen⟩).eq_univ
    ⟨q 0, (q 0).property⟩)

end CriticalPoint
