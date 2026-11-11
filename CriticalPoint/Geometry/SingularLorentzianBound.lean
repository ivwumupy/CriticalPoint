module

public import CriticalPoint.Geometry.SingularLogEnergyBounds
public import CriticalPoint.Analysis.AELimitIntegrableL1
import CriticalPoint.Geometry.RiemannianVolumeNoAtoms
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Lorentzian estimates for singular logarithmic energy

The regularized Lorentzian bounds pass to the actual centered logarithmic energy
by Fatou's lemma. Finiteness of the critical set gives positivity of the energy
almost everywhere; convergence of the regularized averages identifies the
centered limit. No Morse or regular-zero hypothesis is used. The normalized
version applies the same estimate when the actual logarithmic mean is zero.
-/

public section
open Bundle Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M]

/-- The actual centered logarithmic energy inherits the regularized Lorentzian
bound with the same constant. Integrability follows from Fatou, not totalized
integration at the singular points. -/
theorem integral_centered_weightedLogEnergyGradient_lorentzian_le_of_regularized_bounds
    (g : SmoothMetric M) (C₀ : ℝ) (hC₀ : 0 < C₀) (u : M → ℝ) (lam : ℝ)
    (hu : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩; IsEigenfunction u lam)
    (hlam : 0 < lam) (hcrit : (criticalSet u).Finite)
    (hweight : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩;
      ∀ eps : ℝ, 0 < eps → ∀ R : ℝ, 0 < R →
        (∫ x, regularizedLogEnergyGradient u lam eps x ^ 2 /
          (R ^ 2 + centeredRegularizedLogEnergy (riemannianVolume g) u lam eps x ^ 2)
          ∂riemannianVolume g) ≤ C₀ * Real.pi / R)
    (R : ℝ) (hR : 0 < R) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let v : M → ℝ := fun x ↦ Real.log (energy lam (u x) (gradient u x))
    let L : M → ℝ := fun x ↦ weightedLogEnergyGradient u lam x ^ 2 /
      (R ^ 2 + (v x - ⨍ y, v y ∂riemannianVolume g) ^ 2)
    Integrable L (riemannianVolume g) ∧
      (∫ x, L x ∂riemannianVolume g) ≤ C₀ * Real.pi / R := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let μ := riemannianVolume g
  let v : M → ℝ := fun x ↦ Real.log (energy lam (u x) (gradient u x))
  let a : ℝ := ⨍ y, v y ∂μ
  let eps : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  let w : ℕ → M → ℝ := fun n ↦ centeredRegularizedLogEnergy μ u lam (eps n)
  let A : ℕ → M → ℝ := fun n ↦ regularizedLogEnergyGradient u lam (eps n)
  let f : ℕ → M → ℝ := fun n x ↦ A n x ^ 2 / (R ^ 2 + w n x ^ 2)
  let L : M → ℝ := fun x ↦ weightedLogEnergyGradient u lam x ^ 2 /
    (R ^ 2 + (v x - a) ^ 2)
  have heps (n : ℕ) : 0 < eps n := by dsimp [eps]; positivity
  have hepslim : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨_hvint, hmean⟩ := integrable_logEnergy_of_regularized_lorentzian_bounds
    g C₀ hC₀ u lam hu hlam hcrit hweight
  have hw (n : ℕ) : Continuous (w n) :=
    (regularizedLogEnergy_contMDiff u hu.1 lam (eps n) hlam.le (heps n)).continuous.sub
      continuous_const
  have hf (n : ℕ) : Integrable (f n) μ := by
    have hA : MemLp (A n) 2 μ :=
      memLp_regularizedLogEnergyGradient g u hu.1 lam (eps n) hlam.le (heps n) 2
    let B : M → ℝ := fun x ↦ A n x / Real.sqrt (R ^ 2 + w n x ^ 2)
    have hD : Continuous (fun x : M ↦ Real.sqrt (R ^ 2 + w n x ^ 2)) :=
      Real.continuous_sqrt.comp (continuous_const.add ((hw n).pow 2))
    have hB : MemLp B 2 μ := by
      apply (hA.const_mul (1 / R)).mono'
        (hA.aestronglyMeasurable.div₀ hD.measurable.aestronglyMeasurable)
      exact Eventually.of_forall fun x ↦ by
        have hDx : R ≤ Real.sqrt (R ^ 2 + w n x ^ 2) := by
          calc
            R = Real.sqrt (R ^ 2) := (Real.sqrt_sq hR.le).symm
            _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
        have hAn : 0 ≤ A n x := regularizedLogEnergyGradient_nonneg u lam (eps n) x
        change ‖A n x / Real.sqrt (R ^ 2 + w n x ^ 2)‖ ≤ (1 / R) * A n x
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hAn (Real.sqrt_nonneg _))]
        simpa only [one_div, div_eq_mul_inv, mul_comm, one_mul, mul_one] using
          div_le_div_of_nonneg_left hAn hR hDx
    apply hB.integrable_sq.congr
    exact Eventually.of_forall fun x ↦ by
      dsimp only [B, f]
      rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ R ^ 2 + w n x ^ 2)]
  have hfnonneg (n : ℕ) (x : M) : 0 ≤ f n x := by dsimp [f]; positivity
  have hbound (n : ℕ) : (∫ x, ‖f n x‖ ∂μ) ≤ C₀ * Real.pi / R := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hfnonneg n _)] using
      hweight (eps n) (heps n) R hR
  have hwm : ∀ᵐ x ∂μ, Tendsto (fun n ↦ w n x) atTop (𝓝 (v x - a)) := by
    filter_upwards [hcrit.countable.ae_notMem μ] with x hx
    have hE : 0 < energy lam (u x) (gradient u x) :=
      (energy_pos_iff hlam).mpr (Or.inl (fun hz ↦ hx ((gradient_eq_zero_iff u x).mp hz)))
    have hlog : Tendsto (fun n ↦ regularizedLogEnergy u lam (eps n) x) atTop (𝓝 (v x)) := by
      have hsum : Tendsto (fun n ↦ energy lam (u x) (gradient u x) + eps n)
          atTop (𝓝 (energy lam (u x) (gradient u x))) := by
        simpa only [add_zero] using tendsto_const_nhds.add hepslim
      exact hsum.log hE.ne'
    exact hlog.sub hmean
  have hAm := ae_tendsto_regularizedLogEnergyGradient μ u lam hlam hcrit eps hepslim
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (L x)) := by
    filter_upwards [hAm, hwm] with x hAx hwx
    exact (hAx.pow 2).div (tendsto_const_nhds.add (hwx.pow 2)) (by positivity)
  have hvm : Measurable v := (energy_contMDiff u hu.1 lam).continuous.measurable.log
  have hLm : AEStronglyMeasurable L μ :=
    ((measurable_weightedLogEnergyGradient u hu.1 lam).pow_const 2 |>.div
      (measurable_const.add ((hvm.sub measurable_const).pow_const 2))).aestronglyMeasurable
  obtain ⟨hLi, hLb⟩ := integrable_of_ae_tendsto_uniform_integral_norm_bound hf hbound hlim hLm
  refine ⟨hLi, ?_⟩
  have hLn (x : M) : 0 ≤ L x := by dsimp [L]; positivity
  simpa only [Real.norm_eq_abs, abs_of_nonneg (hLn _)] using hLb

/-- Zero actual logarithmic mean removes the centering in the inherited
Lorentzian estimate. -/
theorem integral_weightedLogEnergyGradient_lorentzian_le_of_regularized_bounds
    (g : SmoothMetric M) (C₀ : ℝ) (hC₀ : 0 < C₀) (u : M → ℝ) (lam : ℝ)
    (hu : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩; IsEigenfunction u lam)
    (hlam : 0 < lam) (hcrit : (criticalSet u).Finite)
    (hweight : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩;
      ∀ eps : ℝ, 0 < eps → ∀ R : ℝ, 0 < R →
        (∫ x, regularizedLogEnergyGradient u lam eps x ^ 2 /
          (R ^ 2 + centeredRegularizedLogEnergy (riemannianVolume g) u lam eps x ^ 2)
          ∂riemannianVolume g) ≤ C₀ * Real.pi / R)
    (hmean : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩;
      (∫ x, Real.log (energy lam (u x) (gradient u x)) ∂riemannianVolume g) = 0)
    (R : ℝ) (hR : 0 < R) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let L : M → ℝ := fun x ↦ weightedLogEnergyGradient u lam x ^ 2 /
      (R ^ 2 + Real.log (energy lam (u x) (gradient u x)) ^ 2)
    Integrable L (riemannianVolume g) ∧
      (∫ x, L x ∂riemannianVolume g) ≤ C₀ * Real.pi / R := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  have ha : (⨍ x, Real.log (energy lam (u x) (gradient u x)) ∂riemannianVolume g) = 0 := by
    rw [average_eq, hmean, smul_zero]
  simpa only [ha, sub_zero] using
    integral_centered_weightedLogEnergyGradient_lorentzian_le_of_regularized_bounds
      g C₀ hC₀ u lam hu hlam hcrit hweight R hR

end CriticalPoint
