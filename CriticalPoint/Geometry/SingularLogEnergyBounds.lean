module

public import CriticalPoint.Geometry.RegularizedLogEnergyEstimates
public import CriticalPoint.Geometry.SingularLogGradientTransfer
public import CriticalPoint.Analysis.RegularizedLogMean
import CriticalPoint.Geometry.RiemannianVolumeNoAtoms
import CriticalPoint.Geometry.RiemannianVolumePositive
import Mathlib.Topology.Order.Compact

/-!
# Actual logarithmic energy with finitely many critical points

The actual logarithmic energy of a smooth positive-eigenvalue eigenfunction is
integrable if its regularized centered logarithms have a uniform L¹ bound.
A nonzero value of the eigenfunction provides an open positive-volume set on
which the energy is bounded below. Compactness bounds the energy above, and
finiteness of the critical set gives positivity almost everywhere. The abstract
regularized logarithm theorem then also identifies the limit of the averages.
Fatou semicontinuity transfers all finite centered-logarithm Lq bounds and
all subcritical weighted and ordinary gradient Lp bounds, with constants
independent of the eigenfunction and eigenvalue. The regularized Lorentzian
estimate remains an explicit input. The gradient lengths are integrable;
the global weak-gradient identity is proved separately.
This is the singular-logarithm passage in the extension of Gu–Yau, Section 2.3.
-/

@[expose] public section
open Bundle Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M]

/-- Uniform centered regularizations give an integrable actual logarithmic energy
and convergence to its actual Riemannian average. -/
theorem integrable_logEnergy_of_uniform_regularizations
    (g : SmoothMetric M) (u : M → ℝ) (lam : ℝ)
    (hu : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩; IsEigenfunction u lam)
    (hlam : 0 < lam) (hcrit : (criticalSet u).Finite)
    (eps : ℕ → ℝ) (heps : ∀ n, 0 < eps n) (heps1 : ∀ n, eps n ≤ 1)
    (hepslim : Tendsto eps atTop (𝓝 0)) (C : ℝ)
    (hcenter : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩;
      ∀ n, (∫ x, |centeredRegularizedLogEnergy (riemannianVolume g) u lam (eps n) x|
        ∂riemannianVolume g) ≤ C) :
    let : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩;
    Integrable (fun x ↦ Real.log (energy lam (u x) (gradient u x))) (riemannianVolume g) ∧
      Tendsto (fun n ↦ ⨍ x, regularizedLogEnergy u lam (eps n) x ∂riemannianVolume g)
        atTop (𝓝 (⨍ x, Real.log (energy lam (u x) (gradient u x)) ∂riemannianVolume g)) := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let E : M → ℝ := fun x ↦ energy lam (u x) (gradient u x)
  have hE : Continuous E := (energy_contMDiff u hu.1 lam).continuous
  have hEnn (x : M) : 0 ≤ E x := by dsimp [E, energy]; positivity
  have hEae : ∀ᵐ x ∂riemannianVolume g, 0 < E x := by
    filter_upwards [hcrit.countable.ae_notMem (riemannianVolume g)] with x hx
    apply (energy_pos_iff hlam).mpr
    exact Or.inl (fun hz ↦ hx ((gradient_eq_zero_iff u x).mp hz))
  obtain ⟨B, hB⟩ := isCompact_univ.bddAbove_image hE.continuousOn
  have hEB (x : M) : E x ≤ B := hB (mem_image_of_mem E (mem_univ x))
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hu.2.1
  have hE₀ : 0 < E x₀ := (energy_pos_iff hlam).mpr (Or.inr hx₀)
  let a : ℝ := E x₀ / 2
  let S : Set M := {x | a < E x}
  have ha : 0 < a := half_pos hE₀
  have hS : IsOpen S := isOpen_lt continuous_const hE
  have hSpos : 0 < (riemannianVolume g).real S := by
    apply ENNReal.toReal_pos _ (measure_ne_top _ _)
    apply (hS.measure_pos (riemannianVolume g) ?_).ne'
    exact ⟨x₀, by dsimp [S, a]; linarith⟩
  exact integrable_log_of_uniform_centered_regularizations (riemannianVolume g)
    hE.measurable hEnn hEae hEB hS.measurableSet hSpos ha
    (fun _ hx ↦ hx.le) heps heps1 hepslim hcenter

variable [ConnectedSpace M]

/-- The finite-critical eigenfunction has actual integrable logarithmic energy
as soon as the regularized Lorentzian bounds hold uniformly. -/
theorem integrable_logEnergy_of_regularized_lorentzian_bounds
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
    let : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩;
    Integrable (fun x ↦ Real.log (energy lam (u x) (gradient u x))) (riemannianVolume g) ∧
      Tendsto (fun n : ℕ ↦ ⨍ x, regularizedLogEnergy u lam (1 / ((n : ℝ) + 1)) x
        ∂riemannianVolume g) atTop
        (𝓝 (⨍ x, Real.log (energy lam (u x) (gradient u x)) ∂riemannianVolume g)) := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨C, _hC, hb⟩ := (exists_uniform_regularized_logEnergy_bounds g C₀ hC₀).2 1 le_rfl
  have heps (n : ℕ) : 0 < 1 / ((n : ℝ) + 1) := by positivity
  refine integrable_logEnergy_of_uniform_regularizations g u lam hu hlam hcrit
    (fun n ↦ 1 / ((n : ℝ) + 1)) heps (fun n ↦ ?_)
    tendsto_one_div_add_atTop_nhds_zero_nat C ?_
  · exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  · intro n
    obtain ⟨hmem, hbound⟩ := hb u lam (1 / ((n : ℝ) + 1)) hu.1 hlam.le (heps n)
      (hweight _ (heps n))
    norm_num only [ENNReal.ofReal_one] at hmem hbound
    rw [lpNorm_one_eq_integral_norm hmem.aestronglyMeasurable] at hbound
    simpa only [Real.norm_eq_abs] using hbound

/-- Uniform finite-exponent bounds pass to the actual centered logarithmic energy.
All constants are independent of the eigenfunction and eigenvalue. -/
theorem exists_uniform_centered_singular_logEnergy_bounds
    (g : SmoothMetric M) (C₀ : ℝ) (hC₀ : 0 < C₀) (q : ℝ) (hq : 1 ≤ q) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ C : ℝ, 0 < C ∧ ∀ (u : M → ℝ) (lam : ℝ),
      IsEigenfunction u lam → 0 < lam → (criticalSet u).Finite →
      (∀ eps : ℝ, 0 < eps → ∀ R : ℝ, 0 < R →
        (∫ x, regularizedLogEnergyGradient u lam eps x ^ 2 /
          (R ^ 2 + centeredRegularizedLogEnergy (riemannianVolume g) u lam eps x ^ 2)
          ∂riemannianVolume g) ≤ C₀ * Real.pi / R) →
      let v : M → ℝ := fun x ↦ Real.log (energy lam (u x) (gradient u x))
      Integrable v (riemannianVolume g) ∧
        MemLp (fun x ↦ v x - ⨍ y, v y ∂riemannianVolume g)
          (ENNReal.ofReal q) (riemannianVolume g) ∧
        lpNorm (fun x ↦ v x - ⨍ y, v y ∂riemannianVolume g)
          (ENNReal.ofReal q) (riemannianVolume g) ≤ C := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨C, hC, hb⟩ := (exists_uniform_regularized_logEnergy_bounds g C₀ hC₀).2 q hq
  refine ⟨C, hC, ?_⟩
  intro u lam hu hlam hcrit hweight
  dsimp only
  let v : M → ℝ := fun x ↦ Real.log (energy lam (u x) (gradient u x))
  let eps : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  let f : ℕ → M → ℝ := fun n ↦ centeredRegularizedLogEnergy (riemannianVolume g) u lam (eps n)
  have heps (n : ℕ) : 0 < eps n := by dsimp [eps]; positivity
  have hepslim : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨hvint, hmean⟩ := integrable_logEnergy_of_regularized_lorentzian_bounds
    g C₀ hC₀ u lam hu hlam hcrit hweight
  have hf (n : ℕ) := hb u lam (eps n) hu.1 hlam.le (heps n) (hweight _ (heps n))
  have hvm : Measurable v := (energy_contMDiff u hu.1 lam).continuous.measurable.log
  have hlim : ∀ᵐ x ∂riemannianVolume g, Tendsto (fun n ↦ f n x) atTop
      (𝓝 (v x - ⨍ y, v y ∂riemannianVolume g)) := by
    filter_upwards [hcrit.countable.ae_notMem (riemannianVolume g)] with x hx
    have hE : 0 < energy lam (u x) (gradient u x) :=
      (energy_pos_iff hlam).mpr (Or.inl (fun hz ↦ hx ((gradient_eq_zero_iff u x).mp hz)))
    have hlog : Tendsto (fun n ↦ regularizedLogEnergy u lam (eps n) x) atTop (𝓝 (v x)) := by
      have hsum : Tendsto (fun n ↦ energy lam (u x) (gradient u x) + eps n)
          atTop (𝓝 (energy lam (u x) (gradient u x))) := by
        simpa using tendsto_const_nhds.add hepslim
      exact hsum.log hE.ne'
    exact hlog.sub hmean
  have hmem : AEStronglyMeasurable (fun x ↦ v x - ⨍ y, v y ∂riemannianVolume g)
      (riemannianVolume g) := (hvm.sub measurable_const).aestronglyMeasurable
  have hbound : eLpNorm (fun x ↦ v x - ⨍ y, v y ∂riemannianVolume g)
      (ENNReal.ofReal q) (riemannianVolume g) ≤ ENNReal.ofReal C := by
    apply Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall (fun n ↦ ?_))
      (fun n ↦ (hf n).1.aestronglyMeasurable) hmem hlim
    rw [← ofReal_lpNorm (hf n).1]
    exact ENNReal.ofReal_le_ofReal (hf n).2
  have hLp : MemLp (fun x ↦ v x - ⨍ y, v y ∂riemannianVolume g)
      (ENNReal.ofReal q) (riemannianVolume g) := hbound.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hvint, hLp, ?_⟩
  rw [← toReal_eLpNorm]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq (ENNReal.toReal_ofReal hC.le)

/-- Every subcritical weighted and ordinary actual log-gradient norm is uniformly
bounded under the regularized Lorentzian estimate. -/
theorem exists_uniform_singular_logEnergyGradient_bounds
    (g : SmoothMetric M) (C₀ : ℝ) (hC₀ : 0 < C₀) (p : ℝ) (hp : 1 ≤ p) (hp2 : p < 2) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ C : ℝ, 0 < C ∧ ∀ (u : M → ℝ) (lam : ℝ),
      ContMDiff model 𝓘(ℝ, ℝ) ∞ u → 0 < lam → (criticalSet u).Finite →
      (∀ eps : ℝ, 0 < eps → ∀ R : ℝ, 0 < R →
        (∫ x, regularizedLogEnergyGradient u lam eps x ^ 2 /
          (R ^ 2 + centeredRegularizedLogEnergy (riemannianVolume g) u lam eps x ^ 2)
          ∂riemannianVolume g) ≤ C₀ * Real.pi / R) →
      MemLp (weightedLogEnergyGradient u lam) (ENNReal.ofReal p) (riemannianVolume g) ∧
        lpNorm (weightedLogEnergyGradient u lam) (ENNReal.ofReal p) (riemannianVolume g) ≤ C ∧
        MemLp (fun x ↦ ‖gradient (fun y ↦ Real.log (energy lam (u y) (gradient u y))) x‖)
          (ENNReal.ofReal p) (riemannianVolume g) ∧
        lpNorm (fun x ↦ ‖gradient (fun y ↦ Real.log (energy lam (u y) (gradient u y))) x‖)
          (ENNReal.ofReal p) (riemannianVolume g) ≤ C := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨C, hC, hb⟩ := (exists_uniform_regularized_logEnergy_bounds g C₀ hC₀).1 p hp hp2
  refine ⟨C, hC, ?_⟩
  intro u lam hu hlam hcrit hweight
  let eps : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have heps (n : ℕ) : 0 < eps n := by dsimp [eps]; positivity
  have hbound (n : ℕ) : eLpNorm (regularizedLogEnergyGradient u lam (eps n))
      (ENNReal.ofReal p) (riemannianVolume g) ≤ ENNReal.ofReal C := by
    obtain ⟨hA, _, _, hAC⟩ := hb u lam (eps n) hu hlam.le (heps n) (hweight _ (heps n))
    rw [← ofReal_lpNorm hA]
    exact ENNReal.ofReal_le_ofReal hAC
  obtain ⟨hA, hAC, hG, hGC⟩ := memLp_logEnergyGradients_of_regularized_bound
    (riemannianVolume g) u hu lam hlam hcrit eps tendsto_one_div_add_atTop_nhds_zero_nat
    (ENNReal.ofReal p) (ENNReal.ofReal C) ENNReal.ofReal_lt_top hbound
  refine ⟨hA, ?_, hG, ?_⟩
  · rw [← toReal_eLpNorm]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hAC).trans_eq (ENNReal.toReal_ofReal hC.le)
  · rw [← toReal_eLpNorm]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hGC).trans_eq (ENNReal.toReal_ofReal hC.le)

end CriticalPoint
