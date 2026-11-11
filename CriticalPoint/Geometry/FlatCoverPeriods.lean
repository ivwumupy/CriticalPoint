module

public import CriticalPoint.Geometry.PlaneCoverLifts
public import CriticalPoint.Geometry.EuclideanDeckTranslation
public import CriticalPoint.RevisedStatements
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.Analysis.Convex.Contractible

/-! The translation periods of an oriented Euclidean cover in §5.4. -/

@[expose] public section
namespace CriticalPoint

/-- The periods of a map from the plane, as an integral submodule. -/
def coverPeriods {M : Type*} (p : Plane → M) : Submodule ℤ Plane where
  carrier := {b | Function.Periodic p b}
  zero_mem' := fun x ↦ by simp
  add_mem' := fun ha hb ↦ ha.add_period hb
  smul_mem' := fun n _ ha ↦ ha.zsmul n

private theorem plane_linear_part_eq_id (L : Plane ≃ₗᵢ[ℝ] Plane) (b : Plane)
    (hor : 0 < L.toLinearEquiv.toLinearMap.det) (hfree : ∀ x, L x + b ≠ x) :
    ∀ x, L x = x := by
  let e := Complex.orthonormalBasisOneI.repr
  let A := (e.trans L).trans e.symm
  have hdet : A.toLinearEquiv.toLinearMap.det = L.toLinearEquiv.toLinearMap.det :=
    LinearMap.det_conj _ e.symm.toLinearEquiv
  have hA := linear_part_eq_id_of_free_oriented_isometry A (e.symm b) (hdet ▸ hor) (by
    intro z hz
    apply hfree (e z)
    change e.symm (L (e z)) + e.symm b = z at hz
    simpa only [map_add, LinearIsometryEquiv.apply_symm_apply] using congrArg e hz)
  intro x
  simpa [A] using congrArg e (hA (e.symm x))

/-- Every orientation-preserving isometric deck transformation of a covering
by the Euclidean plane is translation by its value at the origin. -/
theorem deck_eq_translation {M : Type*} [TopologicalSpace M] {p : Plane → M}
    (hp : IsCoveringMap p) (h : Plane ≃ₜ Plane) (hh : p ∘ h = p) (hi : Isometry h)
    (hor : 0 < (fderiv ℝ h 0).toLinearMap.det) :
    ∀ x, h x = x + h 0 := by
  let e : Plane ≃ᵢ Plane := ⟨h.toEquiv, hi⟩
  let L := e.toRealLinearIsometryEquiv
  have he (x : Plane) : h x = L x + h 0 := by
    change e x = e.toRealLinearIsometryEquiv x + e 0
    rw [IsometryEquiv.toRealLinearIsometryEquiv_apply, sub_add_cancel]
  have hD : HasFDerivAt (h : Plane → Plane) L.toContinuousLinearEquiv.toContinuousLinearMap 0 := by
    rw [show (h : Plane → Plane) = (fun x ↦ L x + h 0) from funext he]
    exact L.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.add_const _
  by_cases hfix : ∃ x, h x = x
  · obtain ⟨x, hx⟩ := hfix
    rw [deck_eq_refl_of_fixed hp h hh hx]
    simp
  · rw [hD.fderiv] at hor
    have hL := plane_linear_part_eq_id L (h 0) hor
        (fun x hx ↦ hfix ⟨x, (he x).trans hx⟩)
    exact fun x ↦ (he x).trans (congrArg (· + h 0) (hL x))

/-- Identifies every fiber with a coset of the actual period group. -/
theorem fiber_eq_iff_sub_mem_coverPeriods {M : Type*} [TopologicalSpace M] {p : Plane → M}
    (hp : IsCoveringMap p)
    (hdeck : ∀ h : Plane ≃ₜ Plane, p ∘ h = p →
      Isometry h ∧ 0 < (fderiv ℝ h 0).toLinearMap.det) (z w : Plane) :
    p z = p w ↔ z - w ∈ coverPeriods p := by
  constructor
  · intro he
    obtain ⟨h, hh, hw⟩ := exists_deck_of_same_fiber hp he.symm
    obtain ⟨hi, hor⟩ := hdeck h hh
    have htrans := deck_eq_translation hp h hh hi hor
    have hb : z - w = h 0 := by rw [← hw, htrans w]; abel
    intro a
    rw [hb, ← htrans a]
    exact congrFun hh a
  · intro hzw
    simpa using (show Function.Periodic p (z - w) from hzw) w

end CriticalPoint
