module

public import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic

/-! Global rigidity of local Euclidean isometries on the developing plane. -/

public section
open Set AffineMap
open scoped unitInterval

namespace CriticalPoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem dist_le_of_locally_distance_preserving {F : Type*} [MetricSpace F] (f : E → F)
    (h : ∀ x, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
      ∀ a ∈ U, ∀ b ∈ U, dist (f a) (f b) = dist a b) (x y : E) :
    dist (f x) (f y) ≤ dist x y := by
  choose U hopen hmem hdist using h
  let γ (t : I) := lineMap x y (t : ℝ)
  have hγ : Continuous γ := (lipschitzWith_lineMap x y).continuous.comp continuous_subtype_val
  obtain ⟨t, hzero, hmono, ⟨N, hlast⟩, hsub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (fun z ↦ (hopen z).preimage hγ)
      (fun i _ ↦ mem_iUnion.mpr ⟨γ i, hmem _⟩)
  have hstep (n : ℕ) :
      dist (f (γ (t n))) (f (γ (t (n + 1)))) =
        ((t (n + 1) : ℝ) - t n) * dist x y := by
    obtain ⟨z, hz⟩ := hsub n
    have ht := hmono (Nat.le_succ n)
    rw [hdist _ _ (hz (left_mem_Icc.mpr ht)) _ (hz (right_mem_Icc.mpr ht))]
    change dist (lineMap x y _) (lineMap x y _) = _
    have hreal : (t n : ℝ) ≤ t (n + 1) := ht
    rw [dist_lineMap_lineMap, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hreal)]
  have hbound (n : ℕ) : dist (f x) (f (γ (t n))) ≤ (t n : ℝ) * dist x y := by
    induction n with
    | zero => simp [hzero, γ]
    | succ n ih =>
      calc
        _ ≤ dist (f x) (f (γ (t n))) + dist (f (γ (t n))) (f (γ (t (n + 1)))) :=
          dist_triangle _ _ _
        _ ≤ _ := by rw [hstep]; linarith
  simpa [hlast N le_rfl, γ] using hbound N

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A homeomorphism of real normed spaces preserving distances on a neighborhood
of every point is an affine isometry. Applied to a deck homeomorphism in a flat
developing chart, this gives its Euclidean motion. -/
theorem exists_affineIsometryEquiv_of_locally_distance_preserving (e : E ≃ₜ F)
    (h : ∀ x, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
      ∀ a ∈ U, ∀ b ∈ U, dist (e a) (e b) = dist a b) :
    ∃ A : E ≃ᵃⁱ[ℝ] F, ∀ x, A x = e x := by
  have hinv (y : F) : ∃ U : Set F, IsOpen U ∧ y ∈ U ∧
      ∀ a ∈ U, ∀ b ∈ U, dist (e.symm a) (e.symm b) = dist a b := by
    obtain ⟨U, hopen, hmem, hd⟩ := h (e.symm y)
    refine ⟨e.symm ⁻¹' U, hopen.preimage e.symm.continuous, hmem, ?_⟩
    intro a ha b hb
    simpa using (hd (e.symm a) ha (e.symm b) hb).symm
  have hi : Isometry e := isometry_iff_dist_eq.mpr fun x y ↦
    le_antisymm (dist_le_of_locally_distance_preserving e h x y) (by
      simpa using dist_le_of_locally_distance_preserving e.symm hinv (e x) (e y))
  let A : E ≃ᵢ F := ⟨e.toEquiv, hi⟩
  exact ⟨A.toRealAffineIsometryEquiv, fun _ ↦ rfl⟩

end CriticalPoint
