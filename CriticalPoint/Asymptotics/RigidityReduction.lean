module

public import CriticalPoint.Statements
public import CriticalPoint.Asymptotics.Threshold
import Mathlib.Tactic.Push

/-!
# Rigidity implies growth when regularity and absence of symmetry hold

For a fixed metric, assume the local rigidity implication of Theorem 1.1,
Morse/regular-zero eigenfunctions at positive eigenvalues, and no nonzero
local Killing field. Then the uniform conclusion in Theorem 1.2 follows.
Failure of a threshold selects counterexamples with unbounded eigenvalues;
rigidity produces a forbidden Killing field. A final maximum with 1 ensures
positivity of the spectral parameters used in the regularity assumption.

Source: Gu–Yau, `critical-points.pdf`, paragraph preceding Theorem 1.2, p. 2.
All geometric prerequisites are explicit hypotheses. This reduction does not
prove Theorem 1.1 or either cited genericity result.
-/

public section

open Bundle Filter
open scoped Manifold ContDiff

namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

theorem growth_of_rigidity
    (hrigidity : RigidityStatement (M := M))
    (hregular : ∀ (u : M → ℝ) (lam : ℝ), IsEigenfunction u lam →
      0 < lam → IsMorse u ∧ ZeroIsRegular u)
    (hnoKilling : ¬ HasLocalKillingField (M := M)) : GrowthStatement (M := M) := by
  intro N _hN
  let F := {p : (M → ℝ) × ℝ // IsEigenfunction p.1 p.2 ∧ 0 < p.2}
  have hbound : ∃ L : ℝ, ∀ a : F, L ≤ a.val.2 →
      (N : ℕ∞) < (criticalSet a.val.1).encard := by
    apply (threshold_iff_no_bad_sequence (fun a : F ↦ a.val.2)
      (fun a ↦ (N : ℕ∞) < (criticalSet a.val.1).encard)).mpr
    rintro ⟨a, ha, hbad⟩
    apply hnoKilling
    apply hrigidity
    refine ⟨N, fun j ↦ (a j).val.1, fun j ↦ (a j).val.2, ha, ?_⟩
    intro j
    have hj := hregular (a j).val.1 (a j).val.2 (a j).property.1 (a j).property.2
    exact ⟨(a j).property.1, hj.1, hj.2, le_of_not_gt (hbad j)⟩
  obtain ⟨L, hL⟩ := hbound
  refine ⟨max L 1, ?_⟩
  intro u lam hu hlam
  have hlampos : 0 < lam := lt_of_lt_of_le zero_lt_one ((le_max_right L 1).trans hlam)
  exact hL ⟨(u, lam), hu, hlampos⟩ ((le_max_left L 1).trans hlam)

end CriticalPoint
