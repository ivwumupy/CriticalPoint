module

public import CriticalPoint.Geometry.SingularLogEnergyBounds
public import CriticalPoint.Analysis.L1L3Interpolation
import CriticalPoint.Analysis.CenteredL1Convergence
import CriticalPoint.Geometry.RiemannianVolumeNoAtoms

/-!
# Strong convergence of regularized logarithmic energies

For a fixed eigenfunction with finitely many critical points, uniform regularized
Lorentzian estimates give strong L3 convergence of the centered regularized
logarithms to the centered actual logarithm. The actual logarithm is integrable
by the finite-mean theorem. Positivity away from the finite critical set orders
the uncentered logarithms, so convergence of their actual averages implies L1
convergence. The uniform centered L12 bound then upgrades it to L3.

The regularized Lorentzian estimate is an explicit input; neither Morse
regularity nor regularity of the zero level is assumed. This supplies the smooth
approximations used in the finite-critical-set extension of Gu–Yau §4.1.
-/

public section
open Bundle Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M]

/-- Smooth centered regularizations converge in L3 to the actual centered
logarithmic energy, including at finitely many energy-zero singularities. -/
theorem tendsto_centeredRegularizedLogEnergy_L3
    (g : SmoothMetric M) (C₀ : ℝ) (hC₀ : 0 < C₀) (u : M → ℝ) (lam : ℝ)
    (hu : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩; IsEigenfunction u lam)
    (hlam : 0 < lam) (hcrit : (criticalSet u).Finite)
    (hweight : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩;
      ∀ eps : ℝ, 0 < eps → ∀ R : ℝ, 0 < R →
        (∫ x, regularizedLogEnergyGradient u lam eps x ^ 2 /
          (R ^ 2 + centeredRegularizedLogEnergy (riemannianVolume g) u lam eps x ^ 2)
          ∂riemannianVolume g) ≤ C₀ * Real.pi / R) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩;
    let v : M → ℝ := fun x ↦ Real.log (energy lam (u x) (gradient u x));
    Tendsto (fun n : ℕ ↦ eLpNorm
      (centeredRegularizedLogEnergy (riemannianVolume g) u lam (1 / ((n : ℝ) + 1)) -
        (fun x ↦ v x - ⨍ y, v y ∂riemannianVolume g)) 3 (riemannianVolume g))
      atTop (𝓝 0) := by
  let _strongRegularizedLogMetric :
      RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  let μ := riemannianVolume g
  let v : M → ℝ := fun x ↦ Real.log (energy lam (u x) (gradient u x))
  let eps : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  let f : ℕ → M → ℝ := fun n ↦ regularizedLogEnergy u lam (eps n)
  let w : ℕ → M → ℝ := fun n ↦ centeredRegularizedLogEnergy μ u lam (eps n)
  have heps (n : ℕ) : 0 < eps n := by dsimp [eps]; positivity
  obtain ⟨hvint, hmean⟩ := integrable_logEnergy_of_regularized_lorentzian_bounds
    g C₀ hC₀ u lam hu hlam hcrit hweight
  have hfint (n : ℕ) : Integrable (f n) μ :=
    (regularizedLogEnergy_contMDiff u hu.1 lam (eps n) hlam.le (heps n)).continuous
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hle (n : ℕ) : ∀ᵐ x ∂μ, v x ≤ f n x := by
    filter_upwards [hcrit.countable.ae_notMem μ] with x hx
    have hE : 0 < energy lam (u x) (gradient u x) :=
      (energy_pos_iff hlam).mpr
        (Or.inl (fun hz ↦ hx ((gradient_eq_zero_iff u x).mp hz)))
    exact Real.log_le_log hE (le_add_of_nonneg_right (heps n).le)
  have hconv : Tendsto (fun n ↦ eLpNorm
      (w n - (fun x ↦ v x - ⨍ y, v y ∂μ)) 1 μ) atTop (𝓝 0) :=
    tendsto_centered_eLpNorm_one_of_ae_le_of_tendsto_average μ f v hfint hvint hle hmean
  obtain ⟨A, _hA, hb⟩ := (exists_uniform_regularized_logEnergy_bounds g C₀ hC₀).2
    12 (by norm_num)
  have hwb (n : ℕ) : MemLp (w n) 12 μ ∧ lpNorm (w n) 12 μ ≤ A := by
    simpa only [ENNReal.ofReal_ofNat] using
      hb u lam (eps n) hu.1 hlam.le (heps n) (hweight _ (heps n))
  have hbound (n : ℕ) : eLpNorm (w n) 12 μ ≤ ENNReal.ofReal A := by
    rw [← ofReal_lpNorm (hwb n).1]
    exact ENNReal.ofReal_le_ofReal (hwb n).2
  have hvone : MemLp (fun x ↦ v x - ⨍ y, v y ∂μ) 1 μ :=
    memLp_one_iff_integrable.mpr (hvint.sub (integrable_const _))
  exact (memLp_twelve_and_tendsto_three_of_tendsto_one
    hvone (fun n ↦ (hwb n).1)
    ENNReal.ofReal_lt_top hbound hconv).2.2

end CriticalPoint
