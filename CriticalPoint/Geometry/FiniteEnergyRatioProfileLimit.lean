module

public import CriticalPoint.Geometry.FiniteEnergyRatioMomentLimit
import CriticalPoint.Geometry.RiemannianVolumeNoAtoms
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-critical energy-ratio profile limit

Positive-eigenvalue eigenfunctions with finite critical sets, diverging
eigenvalues and a uniform integrable logarithmic-gradient bound have the
same gradient-to-square-root-energy ratio limit `2/π` against every integrable
test. Neither nondegeneracy of critical points nor regularity of zero is assumed.

The finite-critical moment recurrence yields the sine-square reference moments.
Polynomial approximation on `[0,1]` passes them to `sqrt(1-t)`. The totalized
energy ratio is merely measurable, but lies in `[0,1]`, so every continuous
profile is bounded and gives genuinely integrable products with the test.
The square-root profile equals the actual gradient-to-energy ratio outside the
finite critical set; its values at energy-zero points are irrelevant to integrals.

Source: Gu–Yau, Theorem 2.5 and its polynomial-approximation argument, using the
finite-critical extension of the moment limit proved in the imported module.
-/

open Bundle MeasureTheory Set Filter
open scoped Manifold ContDiff Topology ENNReal Polynomial

noncomputable section
namespace CriticalPoint

private lemma reference_moment (k : ℕ) :
    (∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ ^ 2) ^ k) =
      Real.pi * ∏ j ∈ Finset.range k, (2 * (j : ℝ) + 1) / (2 * ((j : ℝ) + 1)) := by
  simp only [← pow_mul]
  simpa only [mul_add, mul_one] using integral_sin_pow_even k

private lemma reference_sqrt :
    (∫ θ in (0 : ℝ)..Real.pi, Real.sqrt (1 - Real.sin θ ^ 2)) = 2 := by
  simp only [← Real.abs_cos_eq_sqrt_one_sub_sin_sq]
  have h1 : (∫ θ in (0 : ℝ)..Real.pi / 2, |Real.cos θ|) = 1 := by
    calc
      _ = ∫ θ in (0 : ℝ)..Real.pi / 2, Real.cos θ := by
        apply intervalIntegral.integral_congr
        intro θ hθ
        rw [uIcc_of_le (by positivity)] at hθ
        exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩)
      _ = 1 := by simp
  have h2 : (∫ θ in Real.pi / 2..Real.pi, |Real.cos θ|) = 1 := by
    calc
      _ = ∫ θ in Real.pi / 2..Real.pi, -Real.cos θ := by
        apply intervalIntegral.integral_congr
        intro θ hθ
        rw [uIcc_of_le (by linarith [Real.pi_pos])] at hθ
        exact abs_of_nonpos (Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1
          (by linarith [hθ.2, Real.pi_pos]))
      _ = 1 := by simp
  have ha := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((Real.continuous_cos.abs).intervalIntegrable (0 : ℝ) (Real.pi / 2))
    ((Real.continuous_cos.abs).intervalIntegrable (Real.pi / 2) Real.pi)
  linarith

private lemma profile_eq_ratio {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (lam u : ℝ) (w : V) (hE : 0 < energy lam u w) :
    Real.sqrt (1 - lam * u ^ 2 / energy lam u w) = ‖w‖ / Real.sqrt (energy lam u w) := by
  have h : 1 - lam * u ^ 2 / energy lam u w = ‖w‖ ^ 2 / energy lam u w := by
    field_simp
    dsimp [energy]
    ring
  rw [h, Real.sqrt_div (sq_nonneg ‖w‖), Real.sqrt_sq (norm_nonneg _)]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

private lemma profile_integrable_mul (g : SmoothMetric M) (φ : M → ℝ)
    (hφ : Integrable φ (riemannianVolume g))
    (t : M → ℝ) (ht : Measurable t) (htRange : ∀ x, 0 ≤ t x ∧ t x ≤ 1)
    (F : ℝ → ℝ) (hF : Continuous F) :
    Integrable (fun x ↦ φ x * F (t x)) (riemannianVolume g) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.image hF.norm).bddAbove
  apply hφ.mul_bdd (hF.measurable.comp ht).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x ↦ hC ⟨t x, htRange x, rfl⟩

private lemma profile_polynomial_limit (g : SmoothMetric M) (t : ℕ → M → ℝ)
    (ht : ∀ n, Measurable (t n)) (htRange : ∀ n x, 0 ≤ t n x ∧ t n x ≤ 1) (φ : M → ℝ)
    (hφ : Integrable φ (riemannianVolume g))
    (hMom : ∀ k : ℕ, Tendsto (fun n ↦ ∫ x, φ x * t n x ^ k ∂riemannianVolume g) atTop
      (𝓝 ((∏ j ∈ Finset.range k, (2 * (j : ℝ) + 1) / (2 * ((j : ℝ) + 1))) *
        ∫ x, φ x ∂riemannianVolume g))) (p : ℝ[X]) :
    Tendsto (fun n ↦ ∫ x, φ x * p.eval (t n x) ∂riemannianVolume g) atTop
      (𝓝 (((∫ θ in (0 : ℝ)..Real.pi, p.eval (Real.sin θ ^ 2)) / Real.pi) *
        ∫ x, φ x ∂riemannianVolume g)) := by
  have hInt (p : ℝ[X]) (n : ℕ) :
      Integrable (fun x ↦ φ x * p.eval (t n x)) (riemannianVolume g) :=
    profile_integrable_mul g φ hφ (t n) (ht n) (htRange n) _ p.continuous
  have hRef (p : ℝ[X]) : IntervalIntegrable (fun θ ↦ p.eval (Real.sin θ ^ 2)) volume 0 Real.pi :=
    (p.continuous.comp (Real.continuous_sin.pow 2)).intervalIntegrable _ _
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      simpa only [Polynomial.eval_add, mul_add, integral_add (hInt p _) (hInt q _),
        intervalIntegral.integral_add (hRef p) (hRef q), add_div, add_mul] using hp.add hq
  | monomial k c =>
      have hRefEq : ((∫ θ in (0 : ℝ)..Real.pi,
            ((Polynomial.monomial k) c).eval (Real.sin θ ^ 2)) / Real.pi) *
          (∫ x, φ x ∂riemannianVolume g) =
          c * ((∏ j ∈ Finset.range k, (2 * (j : ℝ) + 1) / (2 * ((j : ℝ) + 1))) *
            ∫ x, φ x ∂riemannianVolume g) := by
        simp only [Polynomial.eval_monomial, intervalIntegral.integral_const_mul,
          reference_moment]
        field_simp
      rw [hRefEq]
      convert (hMom k).const_mul c using 1
      · ext n
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x ↦ by
          simp only [Polynomial.eval_monomial]
          ring

private lemma profile_sqrt_limit (g : SmoothMetric M) (t : ℕ → M → ℝ)
    (ht : ∀ n, Measurable (t n)) (htRange : ∀ n x, 0 ≤ t n x ∧ t n x ≤ 1)
    (φ : M → ℝ) (hφ : Integrable φ (riemannianVolume g))
    (hMom : ∀ k : ℕ, Tendsto (fun n ↦ ∫ x, φ x * t n x ^ k ∂riemannianVolume g) atTop
      (𝓝 ((∏ j ∈ Finset.range k, (2 * (j : ℝ) + 1) / (2 * ((j : ℝ) + 1))) *
        ∫ x, φ x ∂riemannianVolume g))) :
    Tendsto (fun n ↦ ∫ x, φ x * Real.sqrt (1 - t n x) ∂riemannianVolume g) atTop
      (𝓝 ((2 / Real.pi) * ∫ x, φ x ∂riemannianVolume g)) := by
  let μ := riemannianVolume g
  let F : ℝ → ℝ := fun z ↦ Real.sqrt (1 - z)
  have hF : Continuous F := Real.continuous_sqrt.comp (continuous_const.sub continuous_id)
  have hA : 0 ≤ ∫ x, |φ x| ∂μ := integral_nonneg (fun _ ↦ abs_nonneg _)
  let A : ℝ := ∫ x, |φ x| ∂μ
  have hTest : |∫ x, φ x ∂μ| ≤ A := abs_integral_le_integral_abs
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / (4 * (A + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 F hF.continuousOn δ hδ
  have hInt (n : ℕ) : Integrable (fun x ↦ φ x * F (t n x)) μ :=
    profile_integrable_mul g φ hφ (t n) (ht n) (htRange n) F hF
  have hPInt (n : ℕ) : Integrable (fun x ↦ φ x * p.eval (t n x)) μ :=
    profile_integrable_mul g φ hφ (t n) (ht n) (htRange n) _ p.continuous
  have hErr (n : ℕ) :
      dist (∫ x, φ x * F (t n x) ∂μ) (∫ x, φ x * p.eval (t n x) ∂μ) ≤ δ * A := by
    rw [Real.dist_eq, ← integral_sub (hInt n) (hPInt n)]
    calc
      _ ≤ ∫ x, |φ x * F (t n x) - φ x * p.eval (t n x)| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ x, δ * |φ x| ∂μ := by
        apply integral_mono ((hInt n).sub (hPInt n)).abs (hφ.abs.const_mul δ)
        intro x
        simp only [Pi.sub_apply]
        rw [← mul_sub, abs_mul]
        have hx : |F (t n x) - p.eval (t n x)| ≤ δ := by
          rw [abs_sub_comm]
          exact (hp _ (htRange n x)).le
        nlinarith [abs_nonneg (φ x)]
      _ = δ * A := integral_const_mul _ _
  have hRef : |(∫ θ in (0 : ℝ)..Real.pi, p.eval (Real.sin θ ^ 2)) / Real.pi -
      2 / Real.pi| ≤ δ := by
    rw [← sub_div, ← reference_sqrt]
    change |((∫ θ in (0 : ℝ)..Real.pi, p.eval (Real.sin θ ^ 2)) -
      ∫ θ in (0 : ℝ)..Real.pi, F (Real.sin θ ^ 2)) / Real.pi| ≤ δ
    have hPRef : IntervalIntegrable (fun θ ↦ p.eval (Real.sin θ ^ 2)) volume 0 Real.pi :=
      (p.continuous.comp (Real.continuous_sin.pow 2)).intervalIntegrable _ _
    have hFRef : IntervalIntegrable (fun θ ↦ F (Real.sin θ ^ 2)) volume 0 Real.pi :=
      (hF.comp (Real.continuous_sin.pow 2)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub hPRef hFRef]
    rw [abs_div, abs_of_pos Real.pi_pos]
    apply (div_le_iff₀ Real.pi_pos).mpr
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := Real.pi) (C := δ)
      (f := fun θ ↦ p.eval (Real.sin θ ^ 2) - F (Real.sin θ ^ 2))
      (fun θ _ ↦ by simpa only [Real.norm_eq_abs] using
        (hp (Real.sin θ ^ 2) ⟨sq_nonneg _, Real.sin_sq_le_one _⟩).le)
    simpa only [Real.norm_eq_abs, sub_zero, abs_of_pos Real.pi_pos] using hb
  let b : ℝ := (∫ θ in (0 : ℝ)..Real.pi, p.eval (Real.sin θ ^ 2)) / Real.pi
  have hLast : dist (b * ∫ x, φ x ∂μ) ((2 / Real.pi) * ∫ x, φ x ∂μ) ≤ δ * A := by
    rw [Real.dist_eq, ← sub_mul, abs_mul]
    exact mul_le_mul hRef hTest (abs_nonneg _) hδ.le
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (profile_polynomial_limit g t ht htRange φ hφ hMom p)
    (ε / 2) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hTri := dist_triangle4 (∫ x, φ x * F (t n x) ∂μ)
    (∫ x, φ x * p.eval (t n x) ∂μ) (b * ∫ x, φ x ∂μ)
    ((2 / Real.pi) * ∫ x, φ x ∂μ)
  have hMiddle := hN n hn
  have hFirst := hErr n
  have hδA : δ * A < ε / 4 := by
    dsimp only [δ]
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ (by positivity : 0 < 4 * (A + 1))).mpr
    nlinarith
  change dist (∫ x, φ x * F (t n x) ∂μ) ((2 / Real.pi) * ∫ x, φ x ∂μ) < ε
  linarith

/-- The actual gradient-to-square-root-energy ratio has weak-star limit `2/π`
from finite critical sets and uniform integrable logarithmic-gradient bounds. -/
public theorem tendsto_integral_gradient_div_sqrt_energy_of_finite_criticalSet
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
    (hφ : Integrable φ (riemannianVolume g)) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    Tendsto (fun n ↦ ∫ x, φ x * (‖gradient (u n) x‖ /
      Real.sqrt (energy (lam n) (u n x) (gradient (u n) x))) ∂riemannianVolume g) atTop
      (𝓝 ((2 / Real.pi) * ∫ x, φ x ∂riemannianVolume g)) := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let t : ℕ → M → ℝ := fun n x ↦ lam n * u n x ^ 2 /
    energy (lam n) (u n x) (gradient (u n) x)
  have ht (n : ℕ) : Measurable (t n) :=
    (measurable_const.mul ((hu n).1.continuous.measurable.pow_const 2)).div
      (energy_contMDiff (u n) (hu n).1 (lam n)).continuous.measurable
  have htRange (n : ℕ) (x : M) : 0 ≤ t n x ∧ t n x ≤ 1 := by
    have hE0 : 0 ≤ energy (lam n) (u n x) (gradient (u n) x) :=
      add_nonneg (sq_nonneg _) (mul_nonneg (hlam n).le (sq_nonneg _))
    refine ⟨div_nonneg (mul_nonneg (hlam n).le (sq_nonneg _)) hE0, ?_⟩
    by_cases hE : energy (lam n) (u n x) (gradient (u n) x) = 0
    · simp [t, hE]
    · exact (div_le_one (lt_of_le_of_ne hE0 (Ne.symm hE))).mpr
        (le_add_of_nonneg_left (sq_nonneg _))
  have hProf := profile_sqrt_limit g t ht htRange φ hφ
    (fun k ↦ tendsto_integral_energyRatio_pow_of_finite_criticalSet g u lam hu hlam
      hfinite hlog C hG hlamTop φ hφ k)
  have hEq (n : ℕ) : (∫ x, φ x * Real.sqrt (1 - t n x) ∂riemannianVolume g) =
      ∫ x, φ x * (‖gradient (u n) x‖ / Real.sqrt
        (energy (lam n) (u n x) (gradient (u n) x))) ∂riemannianVolume g := by
    apply integral_congr_ae
    filter_upwards [(hfinite n).countable.ae_notMem (riemannianVolume g)] with x hx
    have hE : 0 < energy (lam n) (u n x) (gradient (u n) x) :=
      (energy_pos_iff (hlam n)).mpr
        (Or.inl (fun hzero ↦ hx ((gradient_eq_zero_iff (u n) x).mp hzero)))
    exact congrArg (φ x * ·) (profile_eq_ratio (lam n) (u n x) (gradient (u n) x) hE)
  simpa only [hEq] using hProf

end CriticalPoint
