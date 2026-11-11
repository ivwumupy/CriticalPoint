module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Tactic

/-! The winding obstruction used to select a zero on the two-sphere.
A nonvanishing complex field on a disk has a continuous logarithm. In two
hemisphere charts the difference of these logarithms along the equator
cannot have nonzero winding. -/

@[expose] public section

namespace CriticalPoint

open Complex

private abbrev Disk := Metric.closedBall (0 : ℂ) 1

private theorem exists_disk_log (f : C(Disk, ℂ)) (hf : ∀ z, f z ≠ 0) :
    ∃ F : C(Disk, ℂ), ∀ z, exp (F z) = f z := by
  let : ContractibleSpace Disk := Metric.contractibleSpace_closedBall (by norm_num)
  let : LocallyPathConnectedSpace Disk :=
    (convex_closedBall (0 : ℂ) (1 : ℝ)).locallyPathConnectedSpace
  let origin : Disk := ⟨0, by simp⟩
  obtain ⟨F, ⟨_, hF⟩, _⟩ := isCoveringMapOn_exp.existsUnique_continuousMap_lifts f
    (exp_log (hf origin)) (fun z ↦ hf z)
  exact ⟨F, congrFun hF⟩

/-- Two continuous fields on the closed unit disks have a zero if their
equatorial values differ by a nonzero power of the circle coordinate.
The maps into the disks may use either orientation for the equator.
The trace-free symmetric tensor on the sphere has exponent four. -/
theorem exists_zero_of_disk_clutching
    (f g : C(Metric.closedBall (0 : ℂ) 1, ℂ))
    (a b : C(Circle, Metric.closedBall (0 : ℂ) 1)) (n : ℤ) (hn : n ≠ 0)
    (htransition : ∀ z : Circle, f (a z) = (z : ℂ) ^ n * g (b z)) :
    (∃ p, f p = 0) ∨ (∃ q, g q = 0) := by
  by_contra! h
  obtain ⟨F, hF⟩ := exists_disk_log f h.1
  obtain ⟨G, hG⟩ := exists_disk_log g h.2
  let L (t : ℝ) := F (a (Circle.exp t)) - G (b (Circle.exp t))
  let d (t : ℝ) := L t - (n : ℂ) * (t * I)
  have hd : Continuous d := by dsimp [d, L]; fun_prop
  have hexp (t : ℝ) : exp (d t) = 1 := by
    dsimp [d, L]
    rw [exp_sub, exp_sub, hF, hG, exp_int_mul, htransition, ← Circle.coe_exp]
    field_simp [h.2, (Circle.exp t).coe_ne_zero]
  have heq := isCoveringMap_exp.const_of_comp hd
    (fun x y ↦ Subtype.ext ((hexp x).trans (hexp y).symm)) (2 * Real.pi) 0
  have heq' : (n : ℂ) * ((2 * Real.pi : ℂ) * I) = 0 := by
    simpa [d, L, sub_eq_self] using heq
  exact (mul_ne_zero (Int.cast_ne_zero.mpr hn)
    (mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero)) heq'

end CriticalPoint
