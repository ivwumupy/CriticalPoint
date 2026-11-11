module

public import CriticalPoint.Geometry.EnergyRatioMomentLimit
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weak-star limit of the actual gradient-to-energy ratio

For actual normalized smooth Morse eigenfunctions on a fixed compact connected
Hausdorff smooth Borel surface, assume positive eigenvalues tending to infinity,
regular zero, and a common critical-count bound. The actual ratio
`‖gradient u‖ / sqrt E` converges against every integrable real test to `2/π`.
The original metric, energy, eigenfunction equation, normalization, critical
set and Riemannian volume occur throughout; no distribution or limit premise
is assumed.

The proved power moments of `t = lam*u²/E` are identified with the normalized
sine-square integrals on `[0,π]` using the native sine-power integral formula.
Polynomial induction and genuine integrability give convergence for every
polynomial. Native uniform polynomial approximation on `[0,1]` then gives the
`sqrt(1-t)` limit: both approximation errors are bounded by the uniform error
times the test's `L1` norm. The reference profile is `|cos θ|`, whose integral
on `[0,π]` is `2`. Positive energy and the actual energy identity identify
`sqrt(1-t)` with the gradient-to-square-root-energy ratio pointwise.

Source: Gu–Yau, `critical-points.pdf`, Theorem 2.5 and its proof, pp. 5–6.
This formalizes its final polynomial-approximation step after the exact moment
recurrence and the uniform normalized estimates proved in preceding modules.
The sine-square reference parametrization has the same moments as the source's
cosine-square average; the native integral formula identifies them directly.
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

private lemma integrable_mul_bounded_profile {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {φ t : X → ℝ} {P : ℝ → ℝ} (hφ : Integrable φ μ) (ht : Measurable t)
    (hr : ∀ x, 0 ≤ t x ∧ t x ≤ 1) (hP : Continuous P) :
    Integrable (fun x ↦ φ x * P (t x)) μ := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) hP.continuousOn
  exact hφ.mul_bdd (hP.measurable.comp ht).aestronglyMeasurable
    (.of_forall (fun x ↦ hC _ (hr x)))

private lemma profile_polynomial_limit {X : Type*} [MeasurableSpace X] (μ : Measure X) (t : ℕ → X → ℝ)
    (ht : ∀ n, Measurable (t n)) (htRange : ∀ n x, 0 ≤ t n x ∧ t n x ≤ 1) (φ : X → ℝ)
    (hφ : Integrable φ μ)
    (hMom : ∀ k : ℕ, Tendsto (fun n ↦ ∫ x, φ x * t n x ^ k ∂μ) atTop
      (𝓝 ((∏ j ∈ Finset.range k, (2 * (j : ℝ) + 1) / (2 * ((j : ℝ) + 1))) *
        ∫ x, φ x ∂μ))) (p : ℝ[X]) :
    Tendsto (fun n ↦ ∫ x, φ x * p.eval (t n x) ∂μ) atTop
      (𝓝 (((∫ θ in (0 : ℝ)..Real.pi, p.eval (Real.sin θ ^ 2)) / Real.pi) *
        ∫ x, φ x ∂μ)) := by
  have hInt (p : ℝ[X]) (n : ℕ) :
      Integrable (fun x ↦ φ x * p.eval (t n x)) μ :=
    integrable_mul_bounded_profile μ hφ (ht n) (htRange n) p.continuous
  have hRef (p : ℝ[X]) : IntervalIntegrable (fun θ ↦ p.eval (Real.sin θ ^ 2)) volume 0 Real.pi :=
    (p.continuous.comp (Real.continuous_sin.pow 2)).intervalIntegrable _ _
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      simpa only [Polynomial.eval_add, mul_add, integral_add (hInt p _) (hInt q _),
        intervalIntegral.integral_add (hRef p) (hRef q), add_div, add_mul] using hp.add hq
  | monomial k c =>
      have hRefEq : ((∫ θ in (0 : ℝ)..Real.pi,
            ((Polynomial.monomial k) c).eval (Real.sin θ ^ 2)) / Real.pi) *
          (∫ x, φ x ∂μ) =
          c * ((∏ j ∈ Finset.range k, (2 * (j : ℝ) + 1) / (2 * ((j : ℝ) + 1))) *
            ∫ x, φ x ∂μ) := by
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

/-- The sine-square moments determine the mean speed ratio against any integrable test. -/
public theorem tendsto_sqrt_one_sub_of_sine_square_moments {X : Type*} [MeasurableSpace X] (μ : Measure X) (t : ℕ → X → ℝ)
    (ht : ∀ n, Measurable (t n)) (htRange : ∀ n x, 0 ≤ t n x ∧ t n x ≤ 1)
    (φ : X → ℝ) (hφ : Integrable φ μ)
    (hMom : ∀ k : ℕ, Tendsto (fun n ↦ ∫ x, φ x * t n x ^ k ∂μ) atTop
      (𝓝 ((∏ j ∈ Finset.range k, (2 * (j : ℝ) + 1) / (2 * ((j : ℝ) + 1))) *
        ∫ x, φ x ∂μ))) :
    Tendsto (fun n ↦ ∫ x, φ x * Real.sqrt (1 - t n x) ∂μ) atTop
      (𝓝 ((2 / Real.pi) * ∫ x, φ x ∂μ)) := by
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
    integrable_mul_bounded_profile μ hφ (ht n) (htRange n) hF
  have hPInt (n : ℕ) : Integrable (fun x ↦ φ x * p.eval (t n x)) μ :=
    integrable_mul_bounded_profile μ hφ (ht n) (htRange n) p.continuous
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
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (profile_polynomial_limit μ t ht htRange φ hφ hMom p)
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

/-- The actual gradient-to-square-root-energy ratio converges against all
integrable real tests to the constant `2/π` under the normalized bounded
critical-count eigenfunction hypotheses. -/
public theorem tendsto_integral_gradient_div_sqrt_energy [ConnectedSpace M]
    (g : SmoothMetric M) (N : ℕ) (u : ℕ → M → ℝ) (lam : ℕ → ℝ)
    (hu : letI _energyRatioProfileLimitMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      ∀ n, IsEigenfunction (u n) (lam n))
    (hlam : ∀ n, 0 < lam n)
    (hm : letI _energyRatioProfileLimitMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      ∀ n, IsMorse (u n))
    (hreg : ∀ n, ZeroIsRegular (u n))
    (hN : ∀ n, (criticalSet (u n)).encard ≤ N)
    (hmean : letI _energyRatioProfileLimitMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      ∀ n, (∫ x, Real.log (energy (lam n) (u n x) (gradient (u n) x))
        ∂riemannianVolume g) = 0)
    (hlamTop : Tendsto lam atTop atTop) (φ : M → ℝ)
    (hφ : Integrable φ (riemannianVolume g)) :
    letI _energyRatioProfileLimitMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    Tendsto (fun n ↦ ∫ x, φ x * (‖gradient (u n) x‖ /
      Real.sqrt (energy (lam n) (u n x) (gradient (u n) x))) ∂riemannianVolume g) atTop
      (𝓝 ((2 / Real.pi) * ∫ x, φ x ∂riemannianVolume g)) := by
  let _energyRatioProfileLimitMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let t : ℕ → M → ℝ := fun n x ↦ lam n * u n x ^ 2 /
    energy (lam n) (u n x) (gradient (u n) x)
  have hE (n : ℕ) (x : M) : 0 < energy (lam n) (u n x) (gradient (u n) x) :=
    energy_pos_on_surface (hlam n) (hreg n) x
  have ht (n : ℕ) : Continuous (t n) :=
    (continuous_const.mul ((hu n).1.continuous.pow 2)).div
      (energy_contMDiff (u n) (hu n).1 (lam n)).continuous (fun x ↦ (hE n x).ne')
  have htRange (n : ℕ) (x : M) : 0 ≤ t n x ∧ t n x ≤ 1 :=
    ⟨div_nonneg (mul_nonneg (hlam n).le (sq_nonneg _)) (hE n x).le,
      (div_le_one (hE n x)).mpr (le_add_of_nonneg_left (sq_nonneg _))⟩
  have hProf := tendsto_sqrt_one_sub_of_sine_square_moments (riemannianVolume g) t
    (fun n ↦ (ht n).measurable) htRange φ hφ
    (fun k ↦ tendsto_integral_energyRatio_pow g N u lam hu hlam hm hreg hN hmean hlamTop φ hφ k)
  have hEq (n : ℕ) : (∫ x, φ x * Real.sqrt (1 - t n x) ∂riemannianVolume g) =
      ∫ x, φ x * (‖gradient (u n) x‖ / Real.sqrt
        (energy (lam n) (u n x) (gradient (u n) x))) ∂riemannianVolume g := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x ↦ congrArg (φ x * ·)
      (profile_eq_ratio (lam n) (u n x) (gradient (u n) x) (hE n x))
  simpa only [hEq] using hProf

end CriticalPoint
