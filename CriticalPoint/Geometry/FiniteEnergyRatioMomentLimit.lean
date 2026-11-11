module

public import CriticalPoint.Geometry.FiniteEnergyRatioMoment
public import CriticalPoint.Analysis.SmoothL1Density
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic

/-!
# Energy-ratio moment limits with finite critical sets

Positive-eigenvalue eigenfunctions with finite critical sets, diverging
eigenvalues, and a uniform integrable logarithmic-gradient bound have the
Gu–Yau finite-product moment limits against every integrable test. Energy may
vanish at critical points. The totalized ratio remains measurable and in [0,1].
The finite-singularity recurrence makes its smooth-test error tend to zero;
smooth L1 density then extends the conclusion to all integrable tests.
Source: Gu–Yau Theorem 2.5, using the finite-critical extension of the recurrence.
-/

open Bundle MeasureTheory Set Filter
open scoped Manifold ContDiff ENNReal Topology
noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

private lemma moment_limit_smooth (g : SmoothMetric M) (u : ℕ → M → ℝ) (lam : ℕ → ℝ)
    (hu : letI _momentLimitMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      ∀ n, IsEigenfunction (u n) (lam n))
    (hlam : ∀ n, 0 < lam n)
    (hfinite : ∀ n, (criticalSet (u n)).Finite)
    (hlog : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      ∀ n, Integrable (fun x ↦ ‖gradient (fun y ↦ Real.log
        (energy (lam n) (u n y) (gradient (u n) y))) x‖) (riemannianVolume g))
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
      have h := abs_integral_energyRatio_moment_error_le_of_finite_criticalSet g (u n) (lam n) (hu n) (hlam n)
        (hfinite n) (hlog n) φ hφ (max B 0) (le_max_right _ _) hφB' m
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
    (hf : ∀ n, Measurable (f n)) (hfB : ∀ n x, |f n x| ≤ 1)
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
    hh.mul_bdd (hf n).aestronglyMeasurable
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

/-- The actual energy-ratio powers converge against all L1 tests from a uniform
L1 logarithmic-gradient bound, allowing finitely many energy-zero points. -/
public theorem tendsto_integral_energyRatio_pow_of_finite_criticalSet
    (g : SmoothMetric M) (u : ℕ → M → ℝ) (lam : ℕ → ℝ)
    (hu : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      ∀ n, IsEigenfunction (u n) (lam n))
    (hlam : ∀ n, 0 < lam n)
    (hfinite : ∀ n, (criticalSet (u n)).Finite)
    (hlog : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      ∀ n, Integrable (fun x ↦ ‖gradient (fun y ↦ Real.log
        (energy (lam n) (u n y) (gradient (u n) y))) x‖) (riemannianVolume g))
    (C : ℝ)
    (hG : letI : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      ∀ n, (∫ x, ‖gradient (fun y ↦ Real.log (energy (lam n) (u n y) (gradient (u n) y))) x‖
        ∂riemannianVolume g) ≤ C)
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
  have ht (n : ℕ) : Measurable (t n) :=
    (measurable_const.mul ((hu n).1.continuous.measurable.pow_const 2)).div
      (energy_contMDiff (u n) (hu n).1 (lam n)).continuous.measurable
  have htRange (n : ℕ) (x : M) : 0 ≤ t n x ∧ t n x ≤ 1 := by
    have hE0 : 0 ≤ energy (lam n) (u n x) (gradient (u n) x) := by
      exact add_nonneg (sq_nonneg _) (mul_nonneg (hlam n).le (sq_nonneg _))
    refine ⟨div_nonneg (mul_nonneg (hlam n).le (sq_nonneg _)) hE0, ?_⟩
    by_cases hE : energy (lam n) (u n x) (gradient (u n) x) = 0
    · simp [t, hE]
    · exact (div_le_one (lt_of_le_of_ne hE0 (Ne.symm hE))).mpr
        (le_add_of_nonneg_left (sq_nonneg _))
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
    (fun n ↦ (ht n).pow_const k)
    (fun n x ↦ by rw [abs_of_nonneg (pow_nonneg (htRange n x).1 k)]
                  exact pow_le_one₀ (htRange n x).1 (htRange n x).2)
    (a k) (by rwa [abs_of_nonneg ha0])
    (fun ψ hψ ↦ moment_limit_smooth g u lam hu hlam hfinite hlog hlamTop C hG ψ hψ k) φ hφ

end CriticalPoint
