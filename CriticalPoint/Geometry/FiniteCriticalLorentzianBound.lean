module

public import CriticalPoint.Geometry.RegularizedLogEnergyEstimates
public import CriticalPoint.Analysis.RegularizedLorentzianWeight
public import CriticalPoint.Geometry.FiniteCriticalEnergyEstimate
import CriticalPoint.Geometry.GaussianCurvatureSmoothness

/-!
# Centered regularized Lorentzian energy estimates

A globally smooth primitive vanishing at zero transfers a weighted energy
estimate to the centered logarithm of E + epsilon. The construction includes
nodal critical points and retains the supplied estimate's exact constant.
-/

open Bundle Set MeasureTheory
open scoped Manifold ContDiff

noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M]

/-- A smooth energy estimate for weights vanishing at zero gives an arbitrarily centered
regularized Lorentzian estimate, including at nodal critical points. -/
public theorem integral_regularizedLogEnergyGradient_shifted_le_of_energy_estimate
    (g : SmoothMetric M) (u : M → ℝ) (lam : ℝ)
    (hu : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩; IsEigenfunction u lam)
    (hlam : 0 ≤ lam) (K : ℝ)
    (hestimate : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩;
      ∀ (F : ℝ → ℝ), ContDiff ℝ ∞ F → F 0 = 0 →
        ∀ c : ℝ, 0 ≤ c →
        (∀ x : M, 0 ≤ F (energy lam (u x) (gradient u x)) ∧
          F (energy lam (u x) (gradient u x)) ≤ c) →
        (∫ x, deriv F (energy lam (u x) (gradient u x)) *
          (‖gradient (fun y ↦ energy lam (u y) (gradient u y)) x‖ ^ 2 /
            ‖gradient u x‖ ^ 2) ∂riemannianVolume g) ≤ K * c)
    (eps : ℝ) (heps : 0 < eps) (R : ℝ) (hR : 0 < R) (m : ℝ) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩;
    (∫ x, regularizedLogEnergyGradient u lam eps x ^ 2 /
      (R ^ 2 + (regularizedLogEnergy u lam eps x - m) ^ 2)
      ∂riemannianVolume g) ≤ K * Real.pi / R := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let E : M → ℝ := fun x ↦ energy lam (u x) (gradient u x)
  have hE : Continuous E := (energy_contMDiff u hu.1 lam).continuous
  obtain ⟨B, hB⟩ := isCompact_univ.bddAbove_image hE.continuousOn
  have hEB (x : M) : E x ∈ Icc 0 (max B 0) := by
    refine ⟨?_, (hB (mem_image_of_mem E (mem_univ x))).trans (le_max_left _ _)⟩
    dsimp only [E, energy]
    positivity
  obtain ⟨F, hF, hF0, hFd⟩ := exists_regularizedLorentzianWeight eps R m
    (max B 0) heps hR (le_max_right _ _)
  have hbound := hestimate F hF hF0 (Real.pi / R) (by positivity)
    (fun x ↦ (hFd (E x) (hEB x)).1)
  have heq (x : M) :
      deriv F (E x) * (‖gradient E x‖ ^ 2 / ‖gradient u x‖ ^ 2) =
      regularizedLogEnergyGradient u lam eps x ^ 2 /
        (R ^ 2 + (regularizedLogEnergy u lam eps x - m) ^ 2) := by
    rw [(hFd (E x) (hEB x)).2, regularizedLogEnergyGradient_sq u lam eps hlam heps x]
    change 1 / ((E x + eps) * (R ^ 2 + (Real.log (E x + eps) - m) ^ 2)) *
      (‖gradient E x‖ ^ 2 / ‖gradient u x‖ ^ 2) =
      (‖gradient E x‖ ^ 2 / ((E x + eps) * ‖gradient u x‖ ^ 2)) /
        (R ^ 2 + (Real.log (E x + eps) - m) ^ 2)
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  calc
    _ = ∫ x, deriv F (E x) * (‖gradient E x‖ ^ 2 / ‖gradient u x‖ ^ 2)
        ∂riemannianVolume g := integral_congr_ae (Filter.Eventually.of_forall fun x ↦ (heq x).symm)
    _ ≤ K * (Real.pi / R) := hbound
    _ = K * Real.pi / R := by ring

/-- A smooth energy estimate for weights vanishing at zero gives the centered
regularized Lorentzian estimate, including at nodal critical points. -/
public theorem integral_regularizedLogEnergyGradient_lorentzian_le_of_energy_estimate
    (g : SmoothMetric M) (u : M → ℝ) (lam : ℝ)
    (hu : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩; IsEigenfunction u lam)
    (hlam : 0 ≤ lam) (K : ℝ)
    (hestimate : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩;
      ∀ (F : ℝ → ℝ), ContDiff ℝ ∞ F → F 0 = 0 →
        ∀ c : ℝ, 0 ≤ c →
        (∀ x : M, 0 ≤ F (energy lam (u x) (gradient u x)) ∧
          F (energy lam (u x) (gradient u x)) ≤ c) →
        (∫ x, deriv F (energy lam (u x) (gradient u x)) *
          (‖gradient (fun y ↦ energy lam (u y) (gradient u y)) x‖ ^ 2 /
            ‖gradient u x‖ ^ 2) ∂riemannianVolume g) ≤ K * c)
    (eps : ℝ) (heps : 0 < eps) (R : ℝ) (hR : 0 < R) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩;
    (∫ x, regularizedLogEnergyGradient u lam eps x ^ 2 /
      (R ^ 2 + centeredRegularizedLogEnergy (riemannianVolume g) u lam eps x ^ 2)
      ∂riemannianVolume g) ≤ K * Real.pi / R := by

  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  exact integral_regularizedLogEnergyGradient_shifted_le_of_energy_estimate g u lam hu hlam K
    hestimate eps heps R hR (⨍ x, regularizedLogEnergy u lam eps x ∂riemannianVolume g)

/-- A finite critical-count bound supplies the centered regularized Lorentzian
estimate, with no nondegeneracy or regular-value assumption. -/
public theorem integral_regularizedLogEnergyGradient_lorentzian_le_of_finite_criticalSet
    (g : SmoothMetric M) (u : M → ℝ) (lam : ℝ)
    (hu : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩; IsEigenfunction u lam)
    (hlam : 0 ≤ lam) (N : ℕ) (hN : (criticalSet u).encard ≤ N)
    (eps : ℝ) (heps : 0 < eps) (R : ℝ) (hR : 0 < R) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩;
    (∫ x, regularizedLogEnergyGradient u lam eps x ^ 2 /
      (R ^ 2 + centeredRegularizedLogEnergy (riemannianVolume g) u lam eps x ^ 2)
      ∂riemannianVolume g) ≤
      (4 * Real.pi * (N : ℝ) + 2 * ∫ x, |gaussianCurvature x| ∂riemannianVolume g) *
        Real.pi / R := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  exact integral_regularizedLogEnergyGradient_lorentzian_le_of_energy_estimate
    g u lam hu hlam _
    (fun F hF hF0 c hc hFc ↦ integral_weighted_energy_le_of_finite_criticalSet
      g u lam hu N hN F hF hF0 c hc hFc) eps heps R hR

/-- The regularized estimate has a positive constant uniform over all smooth
eigenfunctions with the given finite critical-count bound. -/
public theorem exists_uniform_finite_critical_regularized_lorentzian_bound
    (g : SmoothMetric M) (N : ℕ) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩;
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (u : M → ℝ) (lam : ℝ),
      IsEigenfunction u lam → 0 ≤ lam → (criticalSet u).encard ≤ N →
      ∀ eps : ℝ, 0 < eps → ∀ R : ℝ, 0 < R →
        (∫ x, regularizedLogEnergyGradient u lam eps x ^ 2 /
          (R ^ 2 + centeredRegularizedLogEnergy (riemannianVolume g) u lam eps x ^ 2)
          ∂riemannianVolume g) ≤ C₀ * Real.pi / R := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let K : ℝ := 4 * Real.pi * (N : ℝ) +
    2 * ∫ x : M, |gaussianCurvature x| ∂riemannianVolume g
  have hK : 0 ≤ K := add_nonneg (by positivity)
    (mul_nonneg (by norm_num) (integral_nonneg (fun _ ↦ abs_nonneg _)))
  refine ⟨K + 1, by linarith, ?_⟩
  intro u lam hu hlam hN eps heps R hR
  apply (integral_regularizedLogEnergyGradient_lorentzian_le_of_finite_criticalSet
    g u lam hu hlam N hN eps heps R hR).trans
  apply div_le_div_of_nonneg_right _ hR.le
  exact mul_le_mul_of_nonneg_right (show K ≤ K + 1 by linarith) Real.pi_pos.le

end CriticalPoint
