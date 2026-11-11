module

public import CriticalPoint.Geometry.EnergyRatioMomentError
public import Mathlib.Topology.Connected.Basic
public import CriticalPoint.Geometry.NormalizedLogEnergyEstimates
public import CriticalPoint.Analysis.SmoothL1Density
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weak-star moments of the actual eigenfunction energy ratio

For a sequence of actual smooth Morse eigenfunctions on a fixed compact
connected Hausdorff smooth Borel surface, assume positive eigenvalues tending
to infinity, regular zero, a common critical-count bound, and zero mean of
logarithmic energy. For every integrable real test and every natural power,
the moment of `t = lam*u²/E` converges to the exact finite-product coefficient
times the test integral. The energy, gradient, eigenfunction equation,
normalization, critical points and volume are the original geometric data.

The uniform normalized logarithmic-energy estimate gives an `L^(12/7)`
gradient bound. Finite-volume Holder makes its `L1` bound uniform, so the
proved quantitative moment error tends to zero for each smooth test. The
exact recurrence and induction give the finite-product moments. The powers
of `t` and the coefficient lie in `[0,1]`; the proved smooth `L1` density
lemma therefore extends convergence to every integrable test by a uniform
approximation estimate. All integral differences use genuine integrability.

Source: Gu–Yau, `critical-points.pdf`, Theorem 2.5 proof, p. 6. This is the
power-moment stage of the weak-star argument. Uniform polynomial approximation
and the square-root profile limit are separate results.
-/

open Bundle
open scoped Manifold ContDiff

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section
namespace CriticalPoint

private lemma gradient_L1_of_L12seven {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (G : α → ℝ) (hG : MemLp G (12 / 7) μ)
    (hG0 : ∀ x, 0 ≤ G x) :
    (∫ x, G x ∂μ) ≤ lpNorm G (12 / 7) μ * μ.real univ ^ (5 / 12 : ℝ) := by
  have hp : (1 : ℝ≥0∞) ≤ 12 / 7 := by
    apply (ENNReal.le_div_iff_mul_le (by simp) (by simp)).mpr
    norm_num
  have h1 : MemLp G 1 μ := hG.mono_exponent hp
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hG.aestronglyMeasurable
  have he : 1 / (1 : ℝ≥0∞).toReal - 1 / (12 / 7 : ℝ≥0∞).toReal = (5 / 12 : ℝ) := by
    norm_num
  rw [he] at h
  have hvfin : μ univ ^ (5 / 12 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ univ)
  have ht := (ENNReal.toReal_le_toReal h1.ne (ENNReal.mul_ne_top hG.ne hvfin)).mpr h
  have hEq : lpNorm G 1 μ = ∫ x, G x ∂μ := by
    rw [lpNorm_one_eq_integral_norm hG.aestronglyMeasurable]
    congr 1
    ext x
    exact Real.norm_of_nonneg (hG0 x)
  simpa only [Measure.real, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    toReal_eLpNorm, hEq] using ht

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

private lemma moment_limit_smooth (g : SmoothMetric M) (u : ℕ → M → ℝ) (lam : ℕ → ℝ)
    (hu : letI _momentLimitMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      ∀ n, IsEigenfunction (u n) (lam n))
    (hlam : ∀ n, 0 < lam n) (hreg : ∀ n, ZeroIsRegular (u n))
    (hlamTop : Tendsto lam atTop atTop) (C : ℝ)
    (hG : letI _momentLimitMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      ∀ n, (∫ x, ‖gradient (fun y ↦ Real.log (energy (lam n) (u n y) (gradient (u n) y))) x‖
        ∂riemannianVolume g) ≤ C)
    (φ : M → ℝ) (hφ : ContMDiff model 𝓘(ℝ, ℝ) ∞ φ) (k : ℕ) :
    letI _momentLimitMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let t : ℕ → M → ℝ := fun n x ↦ lam n * u n x ^ 2 /
      energy (lam n) (u n x) (gradient (u n) x)
    Tendsto (fun n ↦ ∫ x, φ x * t n x ^ k ∂riemannianVolume g) atTop
      (𝓝 ((∏ j ∈ Finset.range k, (2 * (j : ℝ) + 1) / (2 * ((j : ℝ) + 1))) *
        ∫ x, φ x ∂riemannianVolume g)) := by
  let _momentLimitMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let t : ℕ → M → ℝ := fun n x ↦ lam n * u n x ^ 2 /
    energy (lam n) (u n x) (gradient (u n) x)
  let a : ℕ → ℝ := fun m ↦ ∏ j ∈ Finset.range m,
    (2 * (j : ℝ) + 1) / (2 * ((j : ℝ) + 1))
  let I : ℕ → ℕ → ℝ := fun m n ↦ ∫ x, φ x * t n x ^ m ∂riemannianVolume g
  have hBounded := (isCompact_range hφ.continuous.norm).bddAbove
  obtain ⟨B, hφB⟩ := hBounded
  have hφB' (x : M) : |φ x| ≤ max B 0 := by
    have hx : |φ x| ≤ B := by simpa only [Real.norm_eq_abs] using hφB (mem_range_self x)
    exact hx.trans (le_max_left _ _)
  have hRoot := ((Real.tendsto_sqrt_atTop.comp hlamTop).const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have hRec (m : ℕ) : Tendsto (fun n ↦
      2 * ((m : ℝ) + 1) * I (m + 1) n - (2 * (m : ℝ) + 1) * I m n) atTop (𝓝 0) := by
    let D : ℝ := (∫ x, ‖gradient φ x‖ ∂riemannianVolume g) + ((m : ℝ) + 1) * max B 0 * C
    have hD : Tendsto (fun n ↦ D / (2 * Real.sqrt (lam n))) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, Function.comp_apply, Pi.inv_apply, mul_zero] using
        hRoot.inv_tendsto_atTop.const_mul D
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hLe (n : ℕ) : ‖2 * ((m : ℝ) + 1) * I (m + 1) n - (2 * (m : ℝ) + 1) * I m n‖ ≤
        D / (2 * Real.sqrt (lam n)) := by
      have h := abs_integral_energyRatio_moment_error_le g (u n) (lam n) (hu n) (hlam n)
        (hreg n) φ hφ (max B 0) (le_max_right _ _) hφB' m
      rw [Real.norm_eq_abs]
      apply h.trans
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact add_le_add_right (mul_le_mul_of_nonneg_left (hG n) (by positivity)) _
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hLe hD
  change Tendsto (I k) atTop (𝓝 (a k * ∫ x, φ x ∂riemannianVolume g))
  induction k with
  | zero =>
      simpa only [I, a, Finset.range_zero, Finset.prod_empty, pow_zero, mul_one, one_mul]
        using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ ∫ x, φ x ∂riemannianVolume g) atTop _)
  | succ k ih =>
      have hd : 2 * ((k : ℝ) + 1) ≠ 0 := by positivity
      have hlim := ((hRec k).add (ih.const_mul (2 * (k : ℝ) + 1))).div_const
        (2 * ((k : ℝ) + 1))
      have hEq (n : ℕ) :
          (2 * ((k : ℝ) + 1) * I (k + 1) n - (2 * (k : ℝ) + 1) * I k n +
            (2 * (k : ℝ) + 1) * I k n) / (2 * ((k : ℝ) + 1)) = I (k + 1) n := by
        field_simp
        ring
      have ha : (0 + (2 * (k : ℝ) + 1) * (a k * ∫ x, φ x ∂riemannianVolume g)) /
          (2 * ((k : ℝ) + 1)) = a (k + 1) * ∫ x, φ x ∂riemannianVolume g := by
        dsimp only [a]
        rw [Finset.prod_range_succ]
        ring
      simpa only [hEq, ha] using hlim

private lemma moment_limit_L1_transfer (g : SmoothMetric M) (f : ℕ → M → ℝ)
    (hf : ∀ n, Continuous (f n)) (hfB : ∀ n x, |f n x| ≤ 1)
    (a : ℝ) (ha : |a| ≤ 1)
    (hSmooth : ∀ ψ : M → ℝ, ContMDiff model 𝓘(ℝ, ℝ) ∞ ψ →
      Tendsto (fun n ↦ ∫ x, ψ x * f n x ∂riemannianVolume g) atTop
        (𝓝 (a * ∫ x, ψ x ∂riemannianVolume g)))
    (φ : M → ℝ) (hφ : Integrable φ (riemannianVolume g)) :
    Tendsto (fun n ↦ ∫ x, φ x * f n x ∂riemannianVolume g) atTop
      (𝓝 (a * ∫ x, φ x ∂riemannianVolume g)) := by
  let μ := riemannianVolume g
  have hProd (h : M → ℝ) (hh : Integrable h μ) (n : ℕ) :
      Integrable (fun x ↦ h x * f n x) μ :=
    hh.mul_bdd (hf n).measurable.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hfB n x)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨ψ, hψApprox⟩ := exists_smooth_L1_approx g φ hφ (show 0 < ε / 4 by positivity)
  have hψ : Integrable (ψ : M → ℝ) μ :=
    ψ.contMDiff.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let D : ℝ := ∫ x, |φ x - ψ x| ∂μ
  have hErr (n : ℕ) :
      dist (∫ x, φ x * f n x ∂μ) (∫ x, ψ x * f n x ∂μ) ≤ D := by
    rw [Real.dist_eq, ← integral_sub (hProd φ hφ n) (hProd ψ hψ n)]
    apply abs_integral_le_integral_abs.trans
    apply integral_mono ((hProd φ hφ n).sub (hProd ψ hψ n)).abs (hφ.sub hψ).abs
    intro x
    simp only [Pi.sub_apply]
    rw [← sub_mul, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hfB n x)
  have hLast : dist (a * ∫ x, ψ x ∂μ) (a * ∫ x, φ x ∂μ) ≤ D := by
    rw [Real.dist_eq, ← mul_sub, abs_mul]
    have hDiff : |(∫ x, ψ x ∂μ) - (∫ x, φ x ∂μ)| ≤ D := by
      rw [← integral_sub hψ hφ]
      apply abs_integral_le_integral_abs.trans_eq
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x ↦ abs_sub_comm _ _
    exact (mul_le_mul ha hDiff (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hSmooth ψ ψ.contMDiff) (ε / 2)
    (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hTri := dist_triangle4 (∫ x, φ x * f n x ∂μ) (∫ x, ψ x * f n x ∂μ)
    (a * ∫ x, ψ x ∂μ) (a * ∫ x, φ x ∂μ)
  have hMiddle := hN n hn
  have hFirst := hErr n
  change D < ε / 4 at hψApprox
  linarith

/-- Actual energy-ratio powers converge against every integrable real test,
with the exact finite-product moments from the source recurrence. -/
public theorem tendsto_integral_energyRatio_pow [ConnectedSpace M]
    (g : SmoothMetric M) (N : ℕ) (u : ℕ → M → ℝ) (lam : ℕ → ℝ)
    (hu : letI _energyRatioMomentLimitMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      ∀ n, IsEigenfunction (u n) (lam n))
    (hlam : ∀ n, 0 < lam n)
    (hm : letI _energyRatioMomentLimitMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      ∀ n, IsMorse (u n))
    (hreg : ∀ n, ZeroIsRegular (u n))
    (hN : ∀ n, (criticalSet (u n)).encard ≤ N)
    (hmean : letI _energyRatioMomentLimitMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      ∀ n, (∫ x, Real.log (energy (lam n) (u n x) (gradient (u n) x))
        ∂riemannianVolume g) = 0)
    (hlamTop : Tendsto lam atTop atTop) (φ : M → ℝ)
    (hφ : Integrable φ (riemannianVolume g)) (k : ℕ) :
    letI _energyRatioMomentLimitMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let t : ℕ → M → ℝ := fun n x ↦ lam n * u n x ^ 2 /
      energy (lam n) (u n x) (gradient (u n) x)
    Tendsto (fun n ↦ ∫ x, φ x * t n x ^ k ∂riemannianVolume g) atTop
      (𝓝 ((∏ j ∈ Finset.range k, (2 * (j : ℝ) + 1) / (2 * ((j : ℝ) + 1))) *
        ∫ x, φ x ∂riemannianVolume g)) := by
  let _energyRatioMomentLimitMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let t : ℕ → M → ℝ := fun n x ↦ lam n * u n x ^ 2 /
    energy (lam n) (u n x) (gradient (u n) x)
  let a : ℕ → ℝ := fun m ↦ ∏ j ∈ Finset.range m,
    (2 * (j : ℝ) + 1) / (2 * ((j : ℝ) + 1))
  obtain ⟨C, _hC, hUniform⟩ := exists_uniform_normalized_logEnergy_bounds g N
  have hGL1 (n : ℕ) :
      (∫ x, ‖gradient (fun y ↦ Real.log (energy (lam n) (u n y) (gradient (u n) y))) x‖
          ∂riemannianVolume g) ≤ C * (riemannianVolume g).real univ ^ (5 / 12 : ℝ) := by
    obtain ⟨_, hGMem, _, _, _, hGNorm, _, _⟩ :=
      hUniform (u n) (lam n) (hu n) (hlam n) (hm n) (hreg n) (hN n) (hmean n)
    exact (gradient_L1_of_L12seven (riemannianVolume g) _ hGMem (fun _ ↦ norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hGNorm (Real.rpow_nonneg measureReal_nonneg _))
  have ht (n : ℕ) : ContMDiff model 𝓘(ℝ, ℝ) ∞ (t n) := by
    have hE := energy_contMDiff (u n) (hu n).1 (lam n)
    exact (contMDiff_const.mul ((hu n).1.pow 2)).mul
      (hE.inv₀ (fun x ↦ (energy_pos_on_surface (hlam n) (hreg n) x).ne'))
  have htRange (n : ℕ) (x : M) : 0 ≤ t n x ∧ t n x ≤ 1 := by
    have hE := energy_pos_on_surface (hlam n) (hreg n) x
    exact ⟨div_nonneg (mul_nonneg (hlam n).le (sq_nonneg _)) hE.le,
      (div_le_one hE).mpr (le_add_of_nonneg_left (sq_nonneg _))⟩
  have haRange (j : ℕ) :
      0 ≤ (2 * (j : ℝ) + 1) / (2 * ((j : ℝ) + 1)) ∧
        (2 * (j : ℝ) + 1) / (2 * ((j : ℝ) + 1)) ≤ 1 := by
    have hd : 0 < 2 * ((j : ℝ) + 1) := by positivity
    refine ⟨by positivity, (div_le_one hd).mpr ?_⟩
    linarith
  have ha0 : 0 ≤ a k := Finset.prod_nonneg (fun j _ ↦ (haRange j).1)
  have ha1 : a k ≤ 1 := Finset.prod_le_one₀ (fun j _ ↦ (haRange j).1)
    (fun j _ ↦ (haRange j).2)
  exact moment_limit_L1_transfer g (fun n x ↦ t n x ^ k)
    (fun n ↦ (ht n).continuous.pow k)
    (fun n x ↦ by rw [abs_of_nonneg (pow_nonneg (htRange n x).1 k)]
                  exact pow_le_one₀ (htRange n x).1 (htRange n x).2)
    (a k) (by rwa [abs_of_nonneg ha0])
    (fun ψ hψ ↦ moment_limit_smooth g u lam hu hlam hreg hlamTop _ hGL1 ψ hψ k) φ hφ

end CriticalPoint
