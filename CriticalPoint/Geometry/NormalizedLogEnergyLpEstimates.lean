module

public import CriticalPoint.Analysis.SurfaceSobolevPoincareLp
public import CriticalPoint.Analysis.WeightedGradientAbsorptionLp
public import CriticalPoint.Geometry.WeightedLorentzianBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform normalized logarithmic-energy estimates for every source exponent

On a compact connected Hausdorff smooth Borel surface with its given smooth
metric, this module proves Gu–Yau Proposition 2.4 for every real `1 ≤ p < 2`
and every finite real `q ≥ 1`. Separate positive constants, chosen before the
eigenfunction and its eigenvalue, bound the weighted logarithmic-energy gradient
in Lp and the original `v = log E` in Lq. The actual gradient norm is at most
the weighted norm. Every norm has a finite `MemLp` guard. The hypotheses are
positive eigenvalue, Morse critical points, regular zero, at most N critical
points, and zero integral of v against the original Riemannian volume.

For each p, apply the proved surface Sobolev–Poincare inequality at
`p* = 2*p/(2-p)` and dominate the gradient by `weightedLogEnergyGradient u lam`.
The latter is the original weighted length `sqrt(E)/|gradient u| * |gradient v|`,
as proved in `weightedLogEnergyGradient_eq_source`, including critical points.
Set `C₀ = 1 + 4*pi*N + 2*∫ |K|` and `R = 4*pi*C₀*S^2`. The Lorentzian weighted
identity and all-exponent absorption bound both the weighted Lp norm and the
scalar Lp* norm. Enlarging C₀ by one ensures positivity without changing the
asserted existence of uniform constants. For each q choose `p = 2*q/(q+1)`,
so `p* = 2*q`, and apply finite-volume Holder. This includes p = 1 and q = 1.
All operators and norms use the literal metric bundle `⟨g.toRiemannianMetric⟩`.

Source: Gu–Yau, `critical-points.pdf`, p. 5, Proposition 2.4 and Eqs. (2.10)–(2.11),
with the surface and eigenfunction hypotheses on pp. 1–3. This estimate supplies
the all-exponent scalar compactness and weighted projection divergence arguments.
-/

open Bundle Set MeasureTheory
open scoped Manifold ContDiff ENNReal

noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M]

private theorem normalized_logEnergy_at_p
    (g : SmoothMetric M) (N : ℕ) (p : ℝ) (hp : 1 ≤ p) (hp2 : p < 2) :
    letI _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∃ C : ℝ, 0 < C ∧ ∀ (u : M → ℝ) (lam : ℝ),
      IsEigenfunction u lam → 0 < lam → IsMorse u → ZeroIsRegular u →
      (criticalSet u).encard ≤ N →
      (∫ x, Real.log (energy lam (u x) (gradient u x)) ∂riemannianVolume g) = 0 →
      let v : M → ℝ := fun x ↦ Real.log (energy lam (u x) (gradient u x))
      let A : M → ℝ := weightedLogEnergyGradient u lam
      let G : M → ℝ := fun x ↦ ‖gradient v x‖
      MemLp A (ENNReal.ofReal p) (riemannianVolume g) ∧
        MemLp G (ENNReal.ofReal p) (riemannianVolume g) ∧
        MemLp v (ENNReal.ofReal (2 * p / (2 - p))) (riemannianVolume g) ∧
        lpNorm G (ENNReal.ofReal p) (riemannianVolume g) ≤
          lpNorm A (ENNReal.ofReal p) (riemannianVolume g) ∧
        lpNorm A (ENNReal.ofReal p) (riemannianVolume g) ≤ C ∧
        lpNorm v (ENNReal.ofReal (2 * p / (2 - p))) (riemannianVolume g) ≤ C := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨S, hS, hSob⟩ := surface_meanZero_sobolev_lpNorm g p hp hp2
  let μ := riemannianVolume g
  let C₀ : ℝ := 1 + 4 * Real.pi * (N : ℝ) + 2 * ∫ x : M, |gaussianCurvature x| ∂μ
  have hK : 0 ≤ ∫ x : M, |gaussianCurvature x| ∂μ := integral_nonneg fun x ↦ abs_nonneg _
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  let V : ℝ := μ.real univ ^ (1 / (2 * p / (2 - p)))
  let D : ℝ := 4 * Real.pi * C₀ * S * V
  let F : ℝ := 4 * Real.pi * C₀ * S ^ 2 * V
  have hV : 0 ≤ V := Real.rpow_nonneg measureReal_nonneg _
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  refine ⟨1 + D + F, by positivity, ?_⟩
  intro u lam hu hlam hm hreg hN hmean
  let v : M → ℝ := fun x ↦ Real.log (energy lam (u x) (gradient u x))
  let A : M → ℝ := weightedLogEnergyGradient u lam
  let G : M → ℝ := fun x ↦ ‖gradient v x‖
  have hv : ContMDiff model 𝓘(ℝ, ℝ) ∞ v := log_energy_contMDiff u hu.1 hlam hreg
  have hvLp (r : ℝ≥0∞) : MemLp v r μ :=
    hv.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace v)
  have hA : MemLp A (ENNReal.ofReal p) μ :=
    memLp_weightedLogEnergyGradient g u hu.1 lam hlam hreg (ENNReal.ofReal p)
  have hGc : Continuous G := by
    have h := gradient_contMDiff v hv
    simpa only [real_inner_self_eq_norm_sq, Real.sqrt_sq_eq_abs, abs_norm] using
      (h.inner_bundle h).continuous.sqrt
  have hGA (x : M) : ‖G x‖ ≤ A x := by
    simpa only [G, Real.norm_eq_abs, abs_norm] using
      norm_gradient_logEnergy_le_weightedLogEnergyGradient u hu.1 lam hlam hreg x
  have hG : MemLp G (ENNReal.ofReal p) μ :=
    hA.mono' hGc.measurable.aestronglyMeasurable (Filter.Eventually.of_forall hGA)
  have hGnorm : lpNorm G (ENNReal.ofReal p) μ ≤ lpNorm A (ENNReal.ofReal p) μ :=
    lpNorm_mono_real hA hGA
  have hSobA : lpNorm v (ENNReal.ofReal (2 * p / (2 - p))) μ ≤
      S * lpNorm A (ENNReal.ofReal p) μ :=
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
  obtain ⟨hAnorm, hvnorm⟩ := weighted_gradient_absorption_lp μ p hp hp2
    A v C₀ S hC₀ hS hA (hvLp _) hSobA hB hweighted
  refine ⟨hA, hG, hvLp _, hGnorm, ?_, ?_⟩
  · change lpNorm A (ENNReal.ofReal p) μ ≤ 1 + D + F
    change lpNorm A (ENNReal.ofReal p) μ ≤ D at hAnorm
    linarith
  · change lpNorm v (ENNReal.ofReal (2 * p / (2 - p))) μ ≤ 1 + D + F
    change lpNorm v (ENNReal.ofReal (2 * p / (2 - p))) μ ≤ F at hvnorm
    linarith

/-- Proposition 2.4: all subcritical weighted-gradient norms and all finite
scalar norms of the original normalized logarithmic energy are uniformly bounded.
The constants depend only on the exponent, critical-point bound and given metric. -/
public theorem exists_uniform_normalized_logEnergy_lp_bounds
    (g : SmoothMetric M) (N : ℕ) :
    letI _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    (∀ (p : ℝ), 1 ≤ p → p < 2 →
      ∃ C : ℝ, 0 < C ∧ ∀ (u : M → ℝ) (lam : ℝ),
        IsEigenfunction u lam → 0 < lam → IsMorse u → ZeroIsRegular u →
        (criticalSet u).encard ≤ N →
        (∫ x, Real.log (energy lam (u x) (gradient u x)) ∂riemannianVolume g) = 0 →
        let v : M → ℝ := fun x ↦ Real.log (energy lam (u x) (gradient u x))
        let A : M → ℝ := weightedLogEnergyGradient u lam
        let G : M → ℝ := fun x ↦ ‖gradient v x‖
        MemLp A (ENNReal.ofReal p) (riemannianVolume g) ∧
          MemLp G (ENNReal.ofReal p) (riemannianVolume g) ∧
          lpNorm G (ENNReal.ofReal p) (riemannianVolume g) ≤
            lpNorm A (ENNReal.ofReal p) (riemannianVolume g) ∧
          lpNorm A (ENNReal.ofReal p) (riemannianVolume g) ≤ C) ∧
    (∀ (q : ℝ), 1 ≤ q →
      ∃ C : ℝ, 0 < C ∧ ∀ (u : M → ℝ) (lam : ℝ),
        IsEigenfunction u lam → 0 < lam → IsMorse u → ZeroIsRegular u →
        (criticalSet u).encard ≤ N →
        (∫ x, Real.log (energy lam (u x) (gradient u x)) ∂riemannianVolume g) = 0 →
        let v : M → ℝ := fun x ↦ Real.log (energy lam (u x) (gradient u x))
        MemLp v (ENNReal.ofReal q) (riemannianVolume g) ∧
          lpNorm v (ENNReal.ofReal q) (riemannianVolume g) ≤ C) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  constructor
  · intro p hp hp2
    obtain ⟨C, hC, hbound⟩ := normalized_logEnergy_at_p g N p hp hp2
    refine ⟨C, hC, ?_⟩
    intro u lam hu hlam hm hreg hN hmean
    obtain ⟨hA, hG, _, hGA, hAC, _⟩ := hbound u lam hu hlam hm hreg hN hmean
    exact ⟨hA, hG, hGA, hAC⟩
  · intro q hq
    have hqpos : 0 < q := lt_of_lt_of_le zero_lt_one hq
    have hqadd : 0 < q + 1 := by linarith
    let p : ℝ := 2 * q / (q + 1)
    have hp : 1 ≤ p := (le_div_iff₀ hqadd).mpr (by linarith)
    have hp2 : p < 2 := (div_lt_iff₀ hqadd).mpr (by linarith)
    have hstar : 2 * p / (2 - p) = 2 * q := by
      apply (div_eq_iff (sub_pos.mpr hp2).ne').mpr
      dsimp [p]
      field_simp
      ring
    obtain ⟨C, hC, hbound⟩ := normalized_logEnergy_at_p g N p hp hp2
    let μ := riemannianVolume g
    let V : ℝ := μ.real univ ^ (1 / q - 1 / (2 * q))
    have hV : 0 ≤ V := Real.rpow_nonneg measureReal_nonneg _
    refine ⟨1 + C * V, by positivity, ?_⟩
    intro u lam hu hlam hm hreg hN hmean
    let v : M → ℝ := fun x ↦ Real.log (energy lam (u x) (gradient u x))
    obtain ⟨_, _, hvstar, _, _, hvnorm⟩ := hbound u lam hu hlam hm hreg hN hmean
    rw [hstar] at hvstar hvnorm
    have hv : ContMDiff model 𝓘(ℝ, ℝ) ∞ v := log_energy_contMDiff u hu.1 hlam hreg
    have hvq : MemLp v (ENNReal.ofReal q) μ :=
      hv.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace v)
    have hqq : q ≤ 2 * q := by linarith
    have hexp : 0 ≤ 1 / q - 1 / (2 * q) :=
      sub_nonneg.mpr (one_div_le_one_div_of_le hqpos hqq)
    have hVolume := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (ENNReal.ofReal_le_ofReal hqq) hvq.aestronglyMeasurable
    rw [ENNReal.toReal_ofReal hqpos.le,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * q)] at hVolume
    have hvfin : μ univ ^ (1 / q - 1 / (2 * q)) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg hexp (measure_ne_top μ univ)
    have hVolumeR : lpNorm v (ENNReal.ofReal q) μ ≤
        lpNorm v (ENNReal.ofReal (2 * q)) μ * V := by
      have h := (ENNReal.toReal_le_toReal hvq.ne
        (ENNReal.mul_ne_top hvstar.ne hvfin)).mpr hVolume
      simpa only [V, Measure.real, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
        toReal_eLpNorm] using h
    refine ⟨hvq, ?_⟩
    calc
      lpNorm v (ENNReal.ofReal q) μ ≤ lpNorm v (ENNReal.ofReal (2 * q)) μ * V := hVolumeR
      _ ≤ C * V := mul_le_mul_of_nonneg_right hvnorm hV
      _ ≤ 1 + C * V := by linarith

end CriticalPoint
