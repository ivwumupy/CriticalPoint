module

public import CriticalPoint.Geometry.FiniteLogNormalization
public import CriticalPoint.Geometry.SingularLogEnergyBounds
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Normalization of a sequence with finitely many critical points

A diverging eigenfunction sequence with a common finite critical-point bound
admits a positive-eigenvalue tail and termwise positive scalar normalization.
The normalization preserves the exact critical sets and eigenvalues and gives
zero logarithmic mean. Integrability of the actual logarithmic energy is first
an explicit input, then is supplied by uniform regularized Lorentzian estimates.
Neither Morse nondegeneracy nor regularity of the zero level is assumed.

Source: the finite-singularity extension of the normalization in Gu–Yau §2.3.
-/

open Bundle Filter Set MeasureTheory
open scoped Manifold ContDiff Topology

namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M]

/-- Positive-tail logarithmic integrability suffices to normalize a finite-critical
sequence, preserving its common critical-point bound. -/
public theorem exists_normalized_finite_critical_sequence_of_integrable_log
    (g : SmoothMetric M) (N : ℕ) (u : ℕ → M → ℝ) (lam : ℕ → ℝ)
    (hlam : Tendsto lam atTop atTop)
    (hdata : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      ∀ j, IsEigenfunction (u j) (lam j) ∧ (criticalSet (u j)).encard ≤ N)
    (hlog : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      ∀ j, 0 < lam j → Integrable
        (fun x ↦ Real.log (energy (lam j) (u j x) (gradient (u j) x)))
        (riemannianVolume g)) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩;
    ∃ (v : ℕ → M → ℝ) (nu : ℕ → ℝ),
      Tendsto nu atTop atTop ∧
      ∀ j, 1 ≤ nu j ∧ IsEigenfunction (v j) (nu j) ∧
        (criticalSet (v j)).encard ≤ N ∧
        Integrable (fun x ↦ Real.log (energy (nu j) (v j x) (gradient (v j) x)))
          (riemannianVolume g) ∧
        (∫ x, Real.log (energy (nu j) (v j x) (gradient (v j) x))
          ∂riemannianVolume g) = 0 := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨k, hk⟩ := eventually_atTop.mp (hlam.eventually (eventually_ge_atTop (1 : ℝ)))
  have hpos (j : ℕ) : 0 < lam (j + k) :=
    lt_of_lt_of_le zero_lt_one (hk (j + k) (Nat.le_add_left k j))
  have hnorm (j : ℕ) := exists_pos_smul_eigenfunction_normalization_of_integrable_log g
    (u (j + k)) (lam (j + k)) (hpos j) (hdata (j + k)).1
    (finite_of_encard_le_coe (hdata (j + k)).2) (hlog (j + k) (hpos j))
  choose c hc hnormalized using hnorm
  refine ⟨fun j x ↦ c j * u (j + k) x, fun j ↦ lam (j + k),
    hlam.comp (tendsto_add_atTop_nat k), ?_⟩
  intro j
  obtain ⟨he, hcrit, hi, hmean⟩ := hnormalized j
  refine ⟨hk (j + k) (Nat.le_add_left k j), he, ?_, hi, hmean⟩
  rw [hcrit]
  exact (hdata (j + k)).2

variable [ConnectedSpace M]

/-- Uniform regularized Lorentzian estimates supply the logarithmic integrability
needed to normalize the same finite-critical sequence. -/
public theorem exists_normalized_finite_critical_sequence_of_regularized_bounds
    (g : SmoothMetric M) (N : ℕ) (C₀ : ℝ) (hC₀ : 0 < C₀)
    (u : ℕ → M → ℝ) (lam : ℕ → ℝ) (hlam : Tendsto lam atTop atTop)
    (hdata : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      ∀ j, IsEigenfunction (u j) (lam j) ∧ (criticalSet (u j)).encard ≤ N)
    (hweight : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      ∀ j, 0 < lam j → ∀ eps : ℝ, 0 < eps → ∀ R : ℝ, 0 < R →
        (∫ x, regularizedLogEnergyGradient (u j) (lam j) eps x ^ 2 /
          (R ^ 2 + centeredRegularizedLogEnergy (riemannianVolume g)
            (u j) (lam j) eps x ^ 2) ∂riemannianVolume g) ≤ C₀ * Real.pi / R) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩;
    ∃ (v : ℕ → M → ℝ) (nu : ℕ → ℝ),
      Tendsto nu atTop atTop ∧
      ∀ j, 1 ≤ nu j ∧ IsEigenfunction (v j) (nu j) ∧
        (criticalSet (v j)).encard ≤ N ∧
        Integrable (fun x ↦ Real.log (energy (nu j) (v j x) (gradient (v j) x)))
          (riemannianVolume g) ∧
        (∫ x, Real.log (energy (nu j) (v j x) (gradient (v j) x))
          ∂riemannianVolume g) = 0 := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  apply exists_normalized_finite_critical_sequence_of_integrable_log g N u lam hlam hdata
  intro j hj
  exact (integrable_logEnergy_of_regularized_lorentzian_bounds g C₀ hC₀ (u j) (lam j)
    (hdata j).1 hj (finite_of_encard_le_coe (hdata j).2) (hweight j hj)).1

end CriticalPoint
