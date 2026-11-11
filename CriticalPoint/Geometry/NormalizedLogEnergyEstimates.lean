module

public import CriticalPoint.Analysis.SurfaceSobolevPoincare
public import CriticalPoint.Analysis.WeightedGradientAbsorption
public import CriticalPoint.Geometry.WeightedLorentzianBound
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Uniform normalized logarithmic-energy estimates

On a compact connected Hausdorff smooth Borel surface with a fixed smooth metric
`g`, one positive constant depending only on `g` and `N` bounds the actual weighted
logarithmic-energy gradient and the actual gradient of `v = log E` in `L^(12/7)`,
and `v` in both `L^12` and `L^(12/7)`. Here `u` is an actual smooth Morse
eigenfunction with positive eigenvalue, regular zero, at most `N` critical points,
and zero integral of `v` against the original metric's Riemannian volume. The
statement includes each finite-norm guard and chooses the constant before `u`
and its eigenvalue. All gradients, norms, and volume use the exact given metric.

Apply homogeneous surface Sobolev–Poincare to `v`, then dominate its gradient by
the actual weighted length `A = weightedLogEnergyGradient u lam`. Set
`C₀ = 1 + 4*pi*N + 2*∫ |K|` and `R = 4*pi*C₀*S^2`. The proved Lorentzian
weighted bound supplies both `B = A / sqrt(R^2 + v^2)` in `L^2` and the bound
on its squared integral. The finite-norm absorption theorem bounds `A` and `v`
in the required exponents. Gradient domination and finite-volume Holder give
the other two bounds, which are combined into one positive common constant.

Source: Gu–Yau, `critical-points.pdf`, Proposition 2.4 and Eq. (2.10), specialized
to `p = 12/7` and its Sobolev conjugate `12`. This is the eigenfunction-uniform
fixed-exponent estimate used in the compactness argument; its analytic and
geometric prerequisites are proved in the imported modules.
-/

open Bundle Set MeasureTheory
open scoped Manifold ContDiff ENNReal

noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M]

/-- One constant bounds all actual normalized logarithmic-energy norms used by
the fixed-exponent compactness argument, uniformly in the eigenfunction and eigenvalue. -/
public theorem exists_uniform_normalized_logEnergy_bounds (g : SmoothMetric M) (N : ℕ) :
    letI _normalizedLogEnergyMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∃ C : ℝ, 0 < C ∧ ∀ (u : M → ℝ) (lam : ℝ),
      IsEigenfunction u lam → 0 < lam → IsMorse u → ZeroIsRegular u →
      (criticalSet u).encard ≤ N →
      (∫ x, Real.log (energy lam (u x) (gradient u x)) ∂riemannianVolume g) = 0 →
      let v : M → ℝ := fun x ↦ Real.log (energy lam (u x) (gradient u x))
      let A : M → ℝ := weightedLogEnergyGradient u lam
      let G : M → ℝ := fun x ↦ ‖gradient v x‖
      MemLp A (12 / 7) (riemannianVolume g) ∧
        MemLp G (12 / 7) (riemannianVolume g) ∧
        MemLp v 12 (riemannianVolume g) ∧
        MemLp v (12 / 7) (riemannianVolume g) ∧
        lpNorm A (12 / 7) (riemannianVolume g) ≤ C ∧
        lpNorm G (12 / 7) (riemannianVolume g) ≤ C ∧
        lpNorm v 12 (riemannianVolume g) ≤ C ∧
        lpNorm v (12 / 7) (riemannianVolume g) ≤ C := by
  let _normalizedLogEnergyMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨S, hS, hSob⟩ := surface_meanZero_sobolev_twelve_lpNorm g
  let μ := riemannianVolume g
  let C₀ : ℝ := 1 + 4 * Real.pi * (N : ℝ) + 2 * ∫ x : M, |gaussianCurvature x| ∂μ
  have hK : 0 ≤ ∫ x : M, |gaussianCurvature x| ∂μ := integral_nonneg fun x ↦ abs_nonneg _
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  let V : ℝ := μ.real univ ^ (1 / 12 : ℝ)
  let W : ℝ := μ.real univ ^ (1 / 2 : ℝ)
  let D : ℝ := 4 * Real.pi * C₀ * S * V
  let F : ℝ := 4 * Real.pi * C₀ * S ^ 2 * V
  have hV : 0 ≤ V := Real.rpow_nonneg measureReal_nonneg _
  have hW : 0 ≤ W := Real.rpow_nonneg measureReal_nonneg _
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  refine ⟨1 + D + F + F * W, by positivity, ?_⟩
  intro u lam hu hlam hm hreg hN hmean
  let v : M → ℝ := fun x ↦ Real.log (energy lam (u x) (gradient u x))
  let A : M → ℝ := weightedLogEnergyGradient u lam
  let G : M → ℝ := fun x ↦ ‖gradient v x‖
  have hv : ContMDiff model 𝓘(ℝ, ℝ) ∞ v := log_energy_contMDiff u hu.1 hlam hreg
  have hvLp (p : ℝ≥0∞) : MemLp v p μ :=
    hv.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace v)
  have hA : MemLp A (12 / 7) μ :=
    memLp_weightedLogEnergyGradient g u hu.1 lam hlam hreg (12 / 7)
  have hGc : Continuous G := by
    have h := gradient_contMDiff v hv
    simpa only [real_inner_self_eq_norm_sq, Real.sqrt_sq_eq_abs, abs_norm] using
      (h.inner_bundle h).continuous.sqrt
  have hGA (x : M) : ‖G x‖ ≤ A x := by
    simpa only [G, Real.norm_eq_abs, abs_norm] using
      norm_gradient_logEnergy_le_weightedLogEnergyGradient u hu.1 lam hlam hreg x
  have hG : MemLp G (12 / 7) μ :=
    hA.mono' hGc.measurable.aestronglyMeasurable (Filter.Eventually.of_forall hGA)
  have hGnorm : lpNorm G (12 / 7) μ ≤ lpNorm A (12 / 7) μ := lpNorm_mono_real hA hGA
  have hSobA : lpNorm v 12 μ ≤ S * lpNorm A (12 / 7) μ :=
    (hSob v hv hmean).trans (mul_le_mul_of_nonneg_left hGnorm hS.le)
  let R : ℝ := 4 * Real.pi * C₀ * S ^ 2
  have hR : 0 < R := by dsimp [R]; positivity
  let B : M → ℝ := fun x ↦ A x / Real.sqrt (R ^ 2 + v x ^ 2)
  obtain ⟨hB, hweight⟩ :=
    integral_weightedLogEnergyGradient_lorentzian_le g u lam hu hlam hm hreg N hN R hR
  have hBsq (x : M) : B x ^ 2 = A x ^ 2 / (R ^ 2 + v x ^ 2) := by
    dsimp [B]
    rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ R ^ 2 + v x ^ 2)]
  have hweighted : (∫ x, B x ^ 2 ∂μ) ≤ C₀ * Real.pi / R := by
    calc
      _ = ∫ x, A x ^ 2 / (R ^ 2 + v x ^ 2) ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall hBsq)
      _ ≤ (4 * Real.pi * (N : ℝ) + 2 * ∫ x : M, |gaussianCurvature x| ∂μ) *
          Real.pi / R := hweight
      _ ≤ C₀ * Real.pi / R := by
        apply div_le_div_of_nonneg_right _ hR.le
        apply mul_le_mul_of_nonneg_right _ Real.pi_pos.le
        dsimp [C₀]
        linarith
  obtain ⟨hAnorm, hvnorm⟩ := weighted_gradient_absorption_twelve μ A v C₀ S hC₀ hS
    hA (hvLp 12) hSobA hB hweighted
  have hpq : (12 / 7 : ℝ≥0∞) ≤ 12 := by
    apply (ENNReal.div_le_iff (by norm_num) (by norm_num)).mpr
    norm_num
  have hVolume := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq (hvLp 12).aestronglyMeasurable
  have hexp : 1 / (12 / 7 : ℝ≥0∞).toReal - 1 / (12 : ℝ≥0∞).toReal = (1 / 2 : ℝ) := by
    norm_num
  rw [hexp] at hVolume
  have hvfin : μ univ ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ univ)
  have hvsmall : lpNorm v (12 / 7) μ ≤ lpNorm v 12 μ * W := by
    have h := (ENNReal.toReal_le_toReal (hvLp (12 / 7)).ne
      (ENNReal.mul_ne_top (hvLp 12).ne hvfin)).mpr hVolume
    simpa only [W, Measure.real, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, toReal_eLpNorm] using h
  have hvsmall' : lpNorm v (12 / 7) μ ≤ F * W :=
    hvsmall.trans (mul_le_mul_of_nonneg_right hvnorm hW)
  refine ⟨hA, hG, hvLp 12, hvLp (12 / 7), ?_, ?_, ?_, ?_⟩
  · change lpNorm A (12 / 7) μ ≤ 1 + D + F + F * W
    change lpNorm A (12 / 7) μ ≤ D at hAnorm
    nlinarith [mul_nonneg hF hW]
  · change lpNorm G (12 / 7) μ ≤ 1 + D + F + F * W
    change lpNorm A (12 / 7) μ ≤ D at hAnorm
    nlinarith [hGnorm, mul_nonneg hF hW]
  · change lpNorm v 12 μ ≤ 1 + D + F + F * W
    change lpNorm v 12 μ ≤ F at hvnorm
    nlinarith [mul_nonneg hF hW]
  · change lpNorm v (12 / 7) μ ≤ 1 + D + F + F * W
    linarith

end CriticalPoint
