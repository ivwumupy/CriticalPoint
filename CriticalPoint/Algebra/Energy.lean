module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Pointwise eigenfunction energy

The energy at a point is `norm(w)^2 + lam * u^2`, where `w` will be the
Riemannian gradient. For positive `lam`, it is positive exactly when `w` and
`u` do not both vanish. Scaling `u` and its gradient by a positive constant
adds twice its logarithm to the logarithmic energy. Completing a square
proves the mixed-term bound used in the weak convergence and tensor estimates.

Source: Gu–Yau, `critical-points.pdf`, §2.1, §2.3, Theorem 2.5, and §3.3.
These lemmas are algebraic and do not assume an eigenfunction equation.
-/

@[expose] public section

namespace CriticalPoint
variable {V : Type*} [NormedAddCommGroup V]

def energy (lam u : ℝ) (w : V) : ℝ := ‖w‖ ^ 2 + lam * u ^ 2

theorem energy_pos_iff {lam u : ℝ} {w : V} (hlam : 0 < lam) :
    0 < energy lam u w ↔ w ≠ 0 ∨ u ≠ 0 := by
  constructor
  · intro h
    by_contra hn
    have hw : w = 0 := by tauto
    have hu : u = 0 := by tauto
    simp [energy, hw, hu] at h
  · rintro (hw | hu)
    · have hn := norm_pos_iff.mpr hw
      have hs := sq_nonneg u
      unfold energy
      positivity
    · have hs := sq_pos_of_ne_zero hu
      unfold energy
      positivity

theorem energy_pos_of_regular_zero {lam u : ℝ} {w : V} (hlam : 0 < lam)
    (hreg : u = 0 → w ≠ 0) : 0 < energy lam u w := by
  apply (energy_pos_iff hlam).2
  by_cases hu : u = 0
  · exact Or.inl (hreg hu)
  · exact Or.inr hu

variable [NormedSpace ℝ V]

theorem energy_scale (lam u c : ℝ) (w : V) :
    energy lam (c * u) (c • w) = c ^ 2 * energy lam u w := by
  simp only [energy, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

theorem log_energy_scale {lam u c : ℝ} {w : V} (hc : 0 < c)
    (hE : 0 < energy lam u w) :
    Real.log (energy lam (c * u) (c • w)) =
      Real.log (energy lam u w) + 2 * Real.log c := by
  rw [energy_scale, Real.log_mul (pow_ne_zero _ hc.ne') hE.ne', Real.log_pow]
  ring

omit [NormedSpace ℝ V] in
theorem mixed_term_le_energy {lam : ℝ} (hlam : 0 ≤ lam) (u : ℝ) (w : V) :
    2 * Real.sqrt lam * |u| * ‖w‖ ≤ energy lam u w := by
  have hs := sq_nonneg (‖w‖ - Real.sqrt lam * |u|)
  have hroot := Real.sq_sqrt hlam
  have habs : |u| ^ 2 = u ^ 2 := sq_abs u
  unfold energy
  nlinarith

end CriticalPoint
