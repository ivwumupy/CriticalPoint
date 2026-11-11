module

public import CriticalPoint.Analysis.SurfaceSobolevPoincareLp
public import CriticalPoint.Analysis.WeightedGradientAbsorptionLp
public import CriticalPoint.Geometry.EnergyGradientQuotientBound
public import CriticalPoint.Geometry.RiemannianVolumeFinite
public import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform estimates for regularized logarithmic energy

The logarithm of E+epsilon is smooth even at nodal critical points. Its actual
weighted gradient has finite norms for each positive epsilon. After subtracting
the actual Riemannian average, the surface Sobolev inequality and Lorentzian
weighted absorption yield bounds independent of epsilon. The weighted integral
estimate is an explicit input, to be supplied by the finite-critical-set energy
identity. Neither Morse regularity nor regularity of the zero level is assumed.
Source: the regularized extension of Gu–Yau, Section 2, Proposition 2.4.
-/

open Bundle Set MeasureTheory
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

section Metric
variable [RiemannianBundle (TangentSpace model : M → Type _)]

/-- Logarithmic energy regularized by a positive additive scalar. -/
@[expose] public def regularizedLogEnergy (u : M → ℝ) (lam eps : ℝ) (x : M) : ℝ :=
  Real.log (energy lam (u x) (gradient u x) + eps)

/-- The weighted length associated with the regularized logarithmic energy. -/
@[expose] public def regularizedLogEnergyGradient (u : M → ℝ) (lam eps : ℝ)
    (x : M) : ℝ :=
  Real.sqrt (‖gradient (fun y ↦ energy lam (u y) (gradient u y)) x‖ ^ 2 /
    ((energy lam (u x) (gradient u x) + eps) * ‖gradient u x‖ ^ 2))

/-- Center the regularized logarithm using the given measure's actual average. -/
@[expose] public def centeredRegularizedLogEnergy [MeasurableSpace M]
    (μ : Measure M) (u : M → ℝ) (lam eps : ℝ) (x : M) : ℝ :=
  regularizedLogEnergy u lam eps x - ⨍ y, regularizedLogEnergy u lam eps y ∂μ

public theorem regularizedLogEnergyGradient_nonneg (u : M → ℝ) (lam eps : ℝ)
    (x : M) : 0 ≤ regularizedLogEnergyGradient u lam eps x := Real.sqrt_nonneg _

private theorem regularized_energy_pos (u : M → ℝ) (lam eps : ℝ)
    (hlam : 0 ≤ lam) (heps : 0 < eps) (x : M) :
    0 < energy lam (u x) (gradient u x) + eps := by
  dsimp only [energy]
  positivity

public theorem regularizedLogEnergyGradient_sq (u : M → ℝ) (lam eps : ℝ)
    (hlam : 0 ≤ lam) (heps : 0 < eps) (x : M) :
    regularizedLogEnergyGradient u lam eps x ^ 2 =
      ‖gradient (fun y ↦ energy lam (u y) (gradient u y)) x‖ ^ 2 /
        ((energy lam (u x) (gradient u x) + eps) * ‖gradient u x‖ ^ 2) := by
  exact Real.sq_sqrt (div_nonneg (sq_nonneg _)
    (mul_nonneg (regularized_energy_pos u lam eps hlam heps x).le (sq_nonneg _)))

variable [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

public theorem regularizedLogEnergy_contMDiff (u : M → ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (lam eps : ℝ)
    (hlam : 0 ≤ lam) (heps : 0 < eps) :
    ContMDiff model 𝓘(ℝ, ℝ) ∞ (regularizedLogEnergy u lam eps) := by
  intro x
  exact ((Real.contDiffAt_log).mpr
    (regularized_energy_pos u lam eps hlam heps x).ne').contMDiffAt.comp x
    ((energy_contMDiff u hu lam x).add contMDiffAt_const)

omit [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private theorem gradient_sub_const (f : M → ℝ)
    (hf : ContMDiff model 𝓘(ℝ, ℝ) ∞ f) (c : ℝ) (x : M) :
    gradient (fun y ↦ f y - c) x = gradient f x := by
  apply ext_inner_right ℝ
  intro v
  have hleft : inner ℝ (gradient (fun y ↦ f y - c) x) v =
      mvfderiv model (fun y ↦ f y - c) x v := InnerProductSpace.toDual_symm_apply
  have hright : inner ℝ (gradient f x) v = mvfderiv model f x v :=
    InnerProductSpace.toDual_symm_apply
  rw [hleft, hright]
  rw [mvfderiv_fun_sub (hf.mdifferentiableAt (by simp)) mdifferentiableAt_const,
    mvfderiv_const]
  simp

public theorem gradient_regularizedLogEnergy (u : M → ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (lam eps : ℝ)
    (hlam : 0 ≤ lam) (heps : 0 < eps) (x : M) :
    gradient (regularizedLogEnergy u lam eps) x =
      (energy lam (u x) (gradient u x) + eps)⁻¹ •
        gradient (fun y ↦ energy lam (u y) (gradient u y)) x := by
  let E : M → ℝ := fun y ↦ energy lam (u y) (gradient u y)
  have hE := energy_contMDiff u hu lam
  have hpos : 0 < E x + eps := regularized_energy_pos u lam eps hlam heps x
  apply ext_inner_right ℝ
  intro v
  have hleft : inner ℝ (gradient (regularizedLogEnergy u lam eps) x) v =
      mvfderiv model (regularizedLogEnergy u lam eps) x v :=
    InnerProductSpace.toDual_symm_apply
  have hright : inner ℝ (gradient E x) v = mvfderiv model E x v :=
    InnerProductSpace.toDual_symm_apply
  rw [hleft, real_inner_smul_left, hright]
  change mvfderiv model (Real.log ∘ (fun y ↦ E y + eps)) x v = _
  have hdshift : MDifferentiableAt model 𝓘(ℝ, ℝ) (fun y ↦ E y + eps) x :=
    (hE.mdifferentiableAt (by simp)).add mdifferentiableAt_const
  rw [mvfderiv_comp x (Real.hasDerivAt_log hpos.ne').differentiableAt.mdifferentiableAt
    hdshift]
  simp only [ContinuousLinearMap.comp_apply, mvfderiv_eq_fderiv]
  rw [(Real.hasDerivAt_log hpos.ne').hasFDerivAt.fderiv]
  change mvfderiv model (fun y ↦ E y + eps) x v * (E x + eps)⁻¹ =
    (E x + eps)⁻¹ * mvfderiv model E x v
  have hdE : MDifferentiableAt model 𝓘(ℝ, ℝ) E x := hE.mdifferentiableAt (by simp)
  rw [mvfderiv_fun_add hdE mdifferentiableAt_const, mvfderiv_const]
  simp only [add_zero]
  change mvfderiv model E x v * (E x + eps)⁻¹ = (E x + eps)⁻¹ * mvfderiv model E x v
  exact mul_comm _ _

public theorem regularizedLogEnergyGradient_eq_source (u : M → ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (lam eps : ℝ)
    (hlam : 0 ≤ lam) (heps : 0 < eps) (x : M) :
    regularizedLogEnergyGradient u lam eps x =
      Real.sqrt (energy lam (u x) (gradient u x) + eps) / ‖gradient u x‖ *
        ‖gradient (regularizedLogEnergy u lam eps) x‖ := by
  have hpos := regularized_energy_pos u lam eps hlam heps x
  rw [regularizedLogEnergyGradient, gradient_regularizedLogEnergy u hu lam eps hlam heps,
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
    Real.sqrt_div (sq_nonneg _) _, Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_mul hpos.le _, Real.sqrt_sq (norm_nonneg _)]
  have hs : Real.sqrt (energy lam (u x) (gradient u x) + eps) *
      (energy lam (u x) (gradient u x) + eps)⁻¹ =
      (Real.sqrt (energy lam (u x) (gradient u x) + eps))⁻¹ := by
    simpa only [div_eq_mul_inv] using
      (Real.sqrt_div_self (x := energy lam (u x) (gradient u x) + eps))
  simp only [div_eq_mul_inv, mul_inv_rev]
  rw [← hs]
  ring

public theorem norm_gradient_regularizedLogEnergy_le (u : M → ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (lam eps : ℝ)
    (hlam : 0 ≤ lam) (heps : 0 < eps) (x : M) :
    ‖gradient (regularizedLogEnergy u lam eps) x‖ ≤
      regularizedLogEnergyGradient u lam eps x := by
  by_cases hz : gradient u x = 0
  · have hEz : gradient (fun y ↦ energy lam (u y) (gradient u y)) x = 0 := by
      rw [gradient_energy u hu lam x, hz]
      simp only [map_zero, smul_zero, add_zero]
    rw [gradient_regularizedLogEnergy u hu lam eps hlam heps, hEz, smul_zero, norm_zero]
    exact regularizedLogEnergyGradient_nonneg u lam eps x
  · rw [regularizedLogEnergyGradient_eq_source u hu lam eps hlam heps x]
    have hnorm : 0 < ‖gradient u x‖ := norm_pos_iff.mpr hz
    have hEbound : ‖gradient u x‖ ≤ Real.sqrt (energy lam (u x) (gradient u x) + eps) := by
      calc
        _ = Real.sqrt (‖gradient u x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ _ := Real.sqrt_le_sqrt (by
          dsimp only [energy]
          linarith [mul_nonneg hlam (sq_nonneg (u x))])
    have hweight : 1 ≤ Real.sqrt (energy lam (u x) (gradient u x) + eps) / ‖gradient u x‖ :=
      (le_div_iff₀ hnorm).2 (by simpa only [one_mul] using hEbound)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hweight
      (norm_nonneg (gradient (regularizedLogEnergy u lam eps) x))

private theorem regularized_normSq_gradient_continuous (u : M → ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) :
    Continuous (fun x ↦ ‖gradient u x‖ ^ 2) := by
  simpa only [energy, zero_mul, add_zero] using (energy_contMDiff u hu 0).continuous

private theorem regularizedLogEnergyGradient_measurable [MeasurableSpace M] [BorelSpace M]
    (u : M → ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (lam eps : ℝ) :
    Measurable (regularizedLogEnergyGradient u lam eps) := by
  have hN := (regularized_normSq_gradient_continuous
    (fun y ↦ energy lam (u y) (gradient u y)) (energy_contMDiff u hu lam)).measurable
  have hD := (regularized_normSq_gradient_continuous u hu).measurable
  have hE : Measurable (fun x ↦ energy lam (u x) (gradient u x) + eps) :=
    ((energy_contMDiff u hu lam).continuous.add continuous_const).measurable
  exact Real.continuous_sqrt.measurable.comp (hN.div (hE.mul hD))

private theorem exists_bound_regularizedLogEnergyGradient [CompactSpace M]
    (u : M → ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (lam eps : ℝ)
    (hlam : 0 ≤ lam) (heps : 0 < eps) :
    ∃ B : ℝ, ∀ x : M, ‖regularizedLogEnergyGradient u lam eps x‖ ≤ B := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_energyGradient_quotient u hu lam
  refine ⟨Real.sqrt (C / eps), fun x ↦ ?_⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (regularizedLogEnergyGradient_nonneg u lam eps x)]
  apply Real.sqrt_le_sqrt
  change ‖gradient (fun y ↦ energy lam (u y) (gradient u y)) x‖ ^ 2 /
    ((energy lam (u x) (gradient u x) + eps) * ‖gradient u x‖ ^ 2) ≤ C / eps
  have hpos := regularized_energy_pos u lam eps hlam heps x
  calc
    _ = (‖gradient (fun y ↦ energy lam (u y) (gradient u y)) x‖ ^ 2 /
        ‖gradient u x‖ ^ 2) / (energy lam (u x) (gradient u x) + eps) := by
      simp only [div_div, mul_comm]
    _ ≤ C / (energy lam (u x) (gradient u x) + eps) :=
      div_le_div_of_nonneg_right (hC x) hpos.le
    _ ≤ C / eps := div_le_div_of_nonneg_left hC0 heps
      (by dsimp only [energy]; linarith [sq_nonneg ‖gradient u x‖,
        mul_nonneg hlam (sq_nonneg (u x))])

public theorem centeredRegularizedLogEnergy_contMDiff [MeasurableSpace M]
    (μ : Measure M) (u : M → ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u)
    (lam eps : ℝ) (hlam : 0 ≤ lam) (heps : 0 < eps) :
    ContMDiff model 𝓘(ℝ, ℝ) ∞ (centeredRegularizedLogEnergy μ u lam eps) := by
  intro x
  change ContMDiffAt model 𝓘(ℝ, ℝ) ∞
    (fun y ↦ regularizedLogEnergy u lam eps y - ⨍ z, regularizedLogEnergy u lam eps z ∂μ) x
  simp_rw [sub_eq_add_neg]
  exact (regularizedLogEnergy_contMDiff u hu lam eps hlam heps x).add contMDiffAt_const

omit [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
public theorem integral_centeredRegularizedLogEnergy_eq_zero [MeasurableSpace M]
    (μ : Measure M) [IsFiniteMeasure μ] (u : M → ℝ) (lam eps : ℝ) :
    (∫ x, centeredRegularizedLogEnergy μ u lam eps x ∂μ) = 0 :=
  integral_sub_average μ (regularizedLogEnergy u lam eps)

public theorem gradient_centeredRegularizedLogEnergy [MeasurableSpace M]
    (μ : Measure M) (u : M → ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u)
    (lam eps : ℝ) (hlam : 0 ≤ lam) (heps : 0 < eps) (x : M) :
    gradient (centeredRegularizedLogEnergy μ u lam eps) x =
      gradient (regularizedLogEnergy u lam eps) x :=
  gradient_sub_const _ (regularizedLogEnergy_contMDiff u hu lam eps hlam heps) _ x

end Metric

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

public theorem memLp_regularizedLogEnergyGradient (g : SmoothMetric M) (u : M → ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (lam eps : ℝ)
    (hlam : 0 ≤ lam) (heps : 0 < eps) (p : ENNReal) :
    let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    MemLp (regularizedLogEnergyGradient u lam eps) p (riemannianVolume g) := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨B, hB⟩ := exists_bound_regularizedLogEnergyGradient u hu lam eps hlam heps
  exact MemLp.of_bound (regularizedLogEnergyGradient_measurable u hu lam eps).aestronglyMeasurable B
    (Filter.Eventually.of_forall hB)

variable [ConnectedSpace M]

private theorem regularized_logEnergy_at_p
    (g : SmoothMetric M) (C₀ : ℝ) (hC₀ : 0 < C₀) (p : ℝ) (hp : 1 ≤ p) (hp2 : p < 2) :
    letI _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∃ C : ℝ, 0 < C ∧ ∀ (u : M → ℝ) (lam eps : ℝ),
      ContMDiff model 𝓘(ℝ, ℝ) ∞ u → 0 ≤ lam → 0 < eps →
      (∀ R : ℝ, 0 < R →
        (∫ x, regularizedLogEnergyGradient u lam eps x ^ 2 /
          (R ^ 2 + centeredRegularizedLogEnergy (riemannianVolume g) u lam eps x ^ 2)
          ∂riemannianVolume g) ≤ C₀ * Real.pi / R) →
      let v : M → ℝ := centeredRegularizedLogEnergy (riemannianVolume g) u lam eps
      let A : M → ℝ := regularizedLogEnergyGradient u lam eps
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
  let V : ℝ := μ.real univ ^ (1 / (2 * p / (2 - p)))
  let D : ℝ := 4 * Real.pi * C₀ * S * V
  let F : ℝ := 4 * Real.pi * C₀ * S ^ 2 * V
  have hV : 0 ≤ V := Real.rpow_nonneg measureReal_nonneg _
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  refine ⟨1 + D + F, by positivity, ?_⟩
  intro u lam eps hu hlam heps hweight
  let v : M → ℝ := centeredRegularizedLogEnergy (riemannianVolume g) u lam eps
  let A : M → ℝ := regularizedLogEnergyGradient u lam eps
  let G : M → ℝ := fun x ↦ ‖gradient v x‖
  have hv : ContMDiff model 𝓘(ℝ, ℝ) ∞ v := centeredRegularizedLogEnergy_contMDiff (riemannianVolume g) u hu lam eps hlam heps
  have hvLp (r : ℝ≥0∞) : MemLp v r μ :=
    hv.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace v)
  have hA : MemLp A (ENNReal.ofReal p) μ :=
    memLp_regularizedLogEnergyGradient g u hu lam eps hlam heps (ENNReal.ofReal p)
  have hGc : Continuous G := by
    have h := gradient_contMDiff v hv
    simpa only [real_inner_self_eq_norm_sq, Real.sqrt_sq_eq_abs, abs_norm] using
      (h.inner_bundle h).continuous.sqrt
  have hGA (x : M) : ‖G x‖ ≤ A x := by
    dsimp only [G, v]
    rw [gradient_centeredRegularizedLogEnergy (riemannianVolume g) u hu lam eps hlam heps]
    simpa only [Real.norm_eq_abs, abs_norm] using
      norm_gradient_regularizedLogEnergy_le u hu lam eps hlam heps x
  have hG : MemLp G (ENNReal.ofReal p) μ :=
    hA.mono' hGc.measurable.aestronglyMeasurable (Filter.Eventually.of_forall hGA)
  have hGnorm : lpNorm G (ENNReal.ofReal p) μ ≤ lpNorm A (ENNReal.ofReal p) μ :=
    lpNorm_mono_real hA hGA
  have hSobA : lpNorm v (ENNReal.ofReal (2 * p / (2 - p))) μ ≤
      S * lpNorm A (ENNReal.ofReal p) μ :=
    (hSob v hv (integral_centeredRegularizedLogEnergy_eq_zero μ u lam eps)).trans (mul_le_mul_of_nonneg_left hGnorm hS.le)
  let R : ℝ := 4 * Real.pi * C₀ * S ^ 2
  have hR : 0 < R := by dsimp [R]; positivity
  let B : M → ℝ := fun x ↦ A x / Real.sqrt (R ^ 2 + v x ^ 2)
  have hA2 : MemLp A 2 μ := memLp_regularizedLogEnergyGradient g u hu lam eps hlam heps 2
  have hD : Continuous (fun x : M ↦ Real.sqrt (R ^ 2 + v x ^ 2)) :=
    Real.continuous_sqrt.comp (continuous_const.add (hv.continuous.pow 2))
  have hB : MemLp B 2 μ := by
    apply (hA2.const_mul (1 / R)).mono'
      (hA2.aestronglyMeasurable.div₀ hD.measurable.aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun x ↦ by
      have hDx : R ≤ Real.sqrt (R ^ 2 + v x ^ 2) := by
        calc
          R = Real.sqrt (R ^ 2) := (Real.sqrt_sq hR.le).symm
          _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg (v x)))
      have hAn : 0 ≤ A x := regularizedLogEnergyGradient_nonneg u lam eps x
      change ‖A x / Real.sqrt (R ^ 2 + v x ^ 2)‖ ≤ (1 / R) * A x
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hAn (Real.sqrt_nonneg _))]
      simpa only [one_div, div_eq_mul_inv, mul_comm, one_mul, mul_one] using
        div_le_div_of_nonneg_left hAn hR hDx
  have hBsq (x : M) : B x ^ 2 = A x ^ 2 / (R ^ 2 + v x ^ 2) := by
    dsimp [B]
    rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ R ^ 2 + v x ^ 2)]
  have hweighted : (∫ x, B x ^ 2 ∂μ) ≤ C₀ * Real.pi / R := by
    calc
      _ = ∫ x, A x ^ 2 / (R ^ 2 + v x ^ 2) ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall hBsq)
      _ ≤ C₀ * Real.pi / R := hweight R hR
  obtain ⟨hAnorm, hvnorm⟩ := weighted_gradient_absorption_lp μ p hp hp2
    A v C₀ S hC₀ hS hA (hvLp _) hSobA hB hweighted
  refine ⟨hA, hG, hvLp _, hGnorm, ?_, ?_⟩
  · change lpNorm A (ENNReal.ofReal p) μ ≤ 1 + D + F
    change lpNorm A (ENNReal.ofReal p) μ ≤ D at hAnorm
    linarith
  · change lpNorm v (ENNReal.ofReal (2 * p / (2 - p))) μ ≤ 1 + D + F
    change lpNorm v (ENNReal.ofReal (2 * p / (2 - p))) μ ≤ F at hvnorm
    linarith

/-- Uniform subcritical weighted-gradient and finite centered-logarithm norms,
assuming the stated Lorentzian integral estimate. The constants are chosen before
`u`, `lam`, and `eps`; no Morse or zero-level regularity is required. -/
public theorem exists_uniform_regularized_logEnergy_bounds
    (g : SmoothMetric M) (C₀ : ℝ) (hC₀ : 0 < C₀) :
    letI _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    (∀ (p : ℝ), 1 ≤ p → p < 2 →
      ∃ C : ℝ, 0 < C ∧ ∀ (u : M → ℝ) (lam eps : ℝ),
        ContMDiff model 𝓘(ℝ, ℝ) ∞ u → 0 ≤ lam → 0 < eps →
        (∀ R : ℝ, 0 < R →
          (∫ x, regularizedLogEnergyGradient u lam eps x ^ 2 /
            (R ^ 2 + centeredRegularizedLogEnergy (riemannianVolume g) u lam eps x ^ 2)
            ∂riemannianVolume g) ≤ C₀ * Real.pi / R) →
        let v : M → ℝ := centeredRegularizedLogEnergy (riemannianVolume g) u lam eps
        let A : M → ℝ := regularizedLogEnergyGradient u lam eps
        let G : M → ℝ := fun x ↦ ‖gradient v x‖
        MemLp A (ENNReal.ofReal p) (riemannianVolume g) ∧
          MemLp G (ENNReal.ofReal p) (riemannianVolume g) ∧
          lpNorm G (ENNReal.ofReal p) (riemannianVolume g) ≤
            lpNorm A (ENNReal.ofReal p) (riemannianVolume g) ∧
          lpNorm A (ENNReal.ofReal p) (riemannianVolume g) ≤ C) ∧
    (∀ (q : ℝ), 1 ≤ q →
      ∃ C : ℝ, 0 < C ∧ ∀ (u : M → ℝ) (lam eps : ℝ),
        ContMDiff model 𝓘(ℝ, ℝ) ∞ u → 0 ≤ lam → 0 < eps →
        (∀ R : ℝ, 0 < R →
          (∫ x, regularizedLogEnergyGradient u lam eps x ^ 2 /
            (R ^ 2 + centeredRegularizedLogEnergy (riemannianVolume g) u lam eps x ^ 2)
            ∂riemannianVolume g) ≤ C₀ * Real.pi / R) →
        let v : M → ℝ := centeredRegularizedLogEnergy (riemannianVolume g) u lam eps
        MemLp v (ENNReal.ofReal q) (riemannianVolume g) ∧
          lpNorm v (ENNReal.ofReal q) (riemannianVolume g) ≤ C) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  constructor
  · intro p hp hp2
    obtain ⟨C, hC, hbound⟩ := regularized_logEnergy_at_p g C₀ hC₀ p hp hp2
    refine ⟨C, hC, ?_⟩
    intro u lam eps hu hlam heps hweight
    obtain ⟨hA, hG, _, hGA, hAC, _⟩ := hbound u lam eps hu hlam heps hweight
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
    obtain ⟨C, hC, hbound⟩ := regularized_logEnergy_at_p g C₀ hC₀ p hp hp2
    let μ := riemannianVolume g
    let V : ℝ := μ.real univ ^ (1 / q - 1 / (2 * q))
    have hV : 0 ≤ V := Real.rpow_nonneg measureReal_nonneg _
    refine ⟨1 + C * V, by positivity, ?_⟩
    intro u lam eps hu hlam heps hweight
    let v : M → ℝ := centeredRegularizedLogEnergy (riemannianVolume g) u lam eps
    obtain ⟨_, _, hvstar, _, _, hvnorm⟩ := hbound u lam eps hu hlam heps hweight
    rw [hstar] at hvstar hvnorm
    have hv : ContMDiff model 𝓘(ℝ, ℝ) ∞ v := centeredRegularizedLogEnergy_contMDiff (riemannianVolume g) u hu lam eps hlam heps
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
