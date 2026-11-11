module

public import CriticalPoint.Statements
public import CriticalPoint.Geometry.EigenfunctionNormalization
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Normalizing the original bounded-critical-point sequence

The original bounded-critical sequence admits a tail whose eigenvalues are at
least one, followed by positive scalar normalization of each eigenfunction.
The new sequence retains the actual eigenfunction equation, Morse property,
regular zero value and uniform critical-point count, and its eigenvalues still
tend to infinity. Each actual logarithmic energy is integrable and has mean zero
for the original metric and its Riemannian volume.

The tail is selected using the original eigenvalue divergence. The proved scalar
normalization theorem supplies a positive multiplier for each term, preserving
its exact critical set. Countable choice assembles the normalized sequence.
No positivity assumption on all original terms, normalization premise, analytic
metric, orientation or limiting data is introduced.

Source: Gu–Yau, `critical-points.pdf`, the normalization in §2.3 and the sequence
used in §4. This transfers the original Theorem 1.1 input to the proved normalized
estimates; it does not assert the later projection-limit or rigidity conclusion.
-/

open Bundle Filter Set MeasureTheory
open scoped Manifold ContDiff Topology

namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M]

/-- The original bounded critical sequence has a normalized positive-eigenvalue tail. -/
public theorem exists_normalized_bounded_critical_sequence (g : SmoothMetric M)
    (hseq : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      HasBoundedCriticalSequence (M := M)) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩;
    ∃ (N : ℕ) (u : ℕ → M → ℝ) (lam : ℕ → ℝ),
      Tendsto lam atTop atTop ∧
      ∀ j, 1 ≤ lam j ∧ IsEigenfunction (u j) (lam j) ∧
        IsMorse (u j) ∧ ZeroIsRegular (u j) ∧
        (criticalSet (u j)).encard ≤ N ∧
        Integrable (fun x ↦ Real.log (energy (lam j) (u j x) (gradient (u j) x)))
          (riemannianVolume g) ∧
        (∫ x, Real.log (energy (lam j) (u j x) (gradient (u j) x))
          ∂riemannianVolume g) = 0 := by
  let : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨N, u, lam, hlam, hdata⟩ := hseq
  obtain ⟨k, hk⟩ := eventually_atTop.mp (hlam.eventually (eventually_ge_atTop (1 : ℝ)))
  have hnorm (j : ℕ) := exists_pos_smul_eigenfunction_normalization g
    (u (j + k)) (lam (j + k))
    (lt_of_lt_of_le zero_lt_one (hk (j + k) (Nat.le_add_left k j)))
    (hdata (j + k)).1 (hdata (j + k)).2.1 (hdata (j + k)).2.2.1
  choose c hc hnormalized using hnorm
  refine ⟨N, fun j x ↦ c j * u (j + k) x, fun j ↦ lam (j + k),
    hlam.comp (tendsto_add_atTop_nat k), ?_⟩
  intro j
  obtain ⟨he, hm, hr, hcrit, hi, hmean⟩ := hnormalized j
  refine ⟨hk (j + k) (Nat.le_add_left k j), he, hm, hr, ?_, hi, hmean⟩
  rw [hcrit]
  exact (hdata (j + k)).2.2.2

end CriticalPoint
