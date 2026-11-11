module

public import CriticalPoint.Geometry.SingularLogEnergyBounds

/-!
# Uniform normalized finite-critical logarithmic data

Regularized Lorentzian energy control gives the scalar L3, weighted-gradient
L3/2 and actual-gradient L1 data used by the complementary projection limit.
All constants precede the eigenfunction and eigenvalue. No smoothness of the
actual logarithm at the finite energy-zero set is assumed.
-/

open Bundle Set MeasureTheory
open scoped Manifold ContDiff ENNReal

noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M]

/-- Uniform scalar, weighted-gradient and integrable actual-gradient data for
finite-critical normalized eigenfunctions. -/
public theorem exists_uniform_finite_critical_normalized_bounds
    (g : SmoothMetric M) (C₀ : ℝ) (hC₀ : 0 < C₀) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (u : M → ℝ) (lam : ℝ),
      IsEigenfunction u lam → 0 < lam → (criticalSet u).Finite →
      (∫ x, Real.log (energy lam (u x) (gradient u x)) ∂riemannianVolume g) = 0 →
      (∀ eps : ℝ, 0 < eps → ∀ R : ℝ, 0 < R →
        (∫ x, regularizedLogEnergyGradient u lam eps x ^ 2 /
          (R ^ 2 + centeredRegularizedLogEnergy (riemannianVolume g) u lam eps x ^ 2)
          ∂riemannianVolume g) ≤ C₀ * Real.pi / R) →
      MemLp (fun x ↦ Real.log (energy lam (u x) (gradient u x))) 3 (riemannianVolume g) ∧
      MemLp (weightedLogEnergyGradient u lam) (3 / 2) (riemannianVolume g) ∧
      eLpNorm (weightedLogEnergyGradient u lam) (3 / 2) (riemannianVolume g) ≤
        ENNReal.ofReal K ∧
      Integrable (fun x ↦ ‖gradient (fun y ↦ Real.log (energy lam (u y) (gradient u y))) x‖)
        (riemannianVolume g) ∧
      (∫ x, ‖gradient (fun y ↦ Real.log (energy lam (u y) (gradient u y))) x‖
        ∂riemannianVolume g) ≤ K := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨Cs, _hCs, hs⟩ := exists_uniform_centered_singular_logEnergy_bounds
    g C₀ hC₀ 3 (by norm_num)
  obtain ⟨CA, hCA, hA⟩ := exists_uniform_singular_logEnergyGradient_bounds
    g C₀ hC₀ (3 / 2) (by norm_num) (by norm_num)
  obtain ⟨CG, hCG, hG⟩ := exists_uniform_singular_logEnergyGradient_bounds
    g C₀ hC₀ 1 le_rfl (by norm_num)
  refine ⟨CA + CG, by positivity, ?_⟩
  intro u lam hu hlam hcrit hmean hLor
  obtain ⟨_, hsLp, _⟩ := hs u lam hu hlam hcrit hLor
  have havg : (⨍ x, Real.log (energy lam (u x) (gradient u x)) ∂riemannianVolume g) = 0 := by
    rw [average_eq, hmean, smul_zero]
  have hsm : MemLp (fun x ↦ Real.log (energy lam (u x) (gradient u x))) 3
      (riemannianVolume g) := by
    simpa only [havg, sub_zero, ENNReal.ofReal_ofNat] using hsLp
  obtain ⟨hAm, hAb, _, _⟩ := hA u lam hu.1 hlam hcrit hLor
  norm_num only [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
    ENNReal.ofReal_ofNat] at hAm hAb
  obtain ⟨_, _, hGm, hGb⟩ := hG u lam hu.1 hlam hcrit hLor
  norm_num only [ENNReal.ofReal_one] at hGm hGb
  refine ⟨hsm, hAm, ?_, hGm.integrable le_rfl, ?_⟩
  · rw [← ofReal_lpNorm hAm]
    exact ENNReal.ofReal_le_ofReal (hAb.trans (le_add_of_nonneg_right hCG.le))
  · rw [lpNorm_one_eq_integral_norm hGm.aestronglyMeasurable] at hGb
    simp only [Real.norm_eq_abs, abs_norm] at hGb
    exact hGb.trans (le_add_of_nonneg_left hCA.le)

end CriticalPoint
