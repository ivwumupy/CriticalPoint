module

public import CriticalPoint.Geometry.WeightedEnergyIdentity
public import CriticalPoint.Geometry.WeightedLogEnergyGradient
import CriticalPoint.Analysis.SmoothTestMeasureDomination
import CriticalPoint.Geometry.GaussianCurvatureSmoothness
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The general weighted logarithmic-energy bound

For an actual Morse eigenfunction on a compact Hausdorff smooth Borel surface,
with positive eigenvalue, regular zero and at most N critical points, every
measurable extended nonnegative weight h satisfies the logarithmic-energy bound
with the exact constant C₀ = 4πN + 2∫|K|. The gradients, Hessian, Gaussian
curvature and Riemannian volume all use the given smooth metric. The density is
`weightedLogEnergyGradient u lam ^ 2`; its proved source identification is
`E / ‖grad u‖² * ‖grad(log E)‖²`, with totalized division at critical points.
The extended integral includes nonintegrable weights, such as h = 1 on ℝ.

For each nonnegative compactly supported smooth test f, use the primitive
F(s) = ∫_{(-∞,log s]} f. Its range lies in [0,∫ f], and F'(s) = f(log s)/s
for s > 0. The actual weighted energy identity, the critical-count bound and
the curvature integral give the smooth-test inequality with the exact C₀.
Next push the actual volume weighted by the squared logarithmic-energy length
forward under log E. The fixed-function L² bound makes this a finite measure.
The smooth-test measure-domination theorem bounds it by C₀ times Lebesgue
volume. Integration against any measurable nonnegative h then proves the
claimed bound without a regularity or integrability assumption on h.

Source: Gu–Yau, `critical-points.pdf`, p. 4, Proposition 2.3 / Eq. (2.9),
from Proposition 2.2 / Eq. (2.6) and the estimate (2.8). The measurable-weight
statement includes the paper's nonnegative piecewise-continuous weights.
-/

open Bundle Set MeasureTheory Filter
open scoped Manifold ContDiff Topology BigOperators

noncomputable section
namespace CriticalPoint

private theorem logEnergy_test_primitive (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h)
    (hc : HasCompactSupport h) (hn : ∀ t, 0 ≤ h t) :
    ∃ F : ℝ → ℝ, (∀ s, 0 ≤ F s ∧ F s ≤ ∫ t, h t) ∧
      ∀ s, 0 < s → ContDiffAt ℝ ∞ F s ∧
        deriv F s = h (Real.log s) / s := by
  let P : ℝ → ℝ := fun t ↦ ∫ r in Iic t, h r
  have hi : Integrable h := hh.continuous.integrable_of_hasCompactSupport hc
  have hd (t : ℝ) : HasDerivAt P (h t) t := by
    have heq : P = fun t ↦ (∫ r in (0 : ℝ)..t, h r) + ∫ r in Iic 0, h r := by
      funext t
      have hsub := intervalIntegral.integral_Iic_sub_Iic
        (a := (0 : ℝ)) (b := t) hi.integrableOn hi.integrableOn
      dsimp only [P]
      linarith
    rw [heq]
    exact (intervalIntegral.integral_hasDerivAt_right (hh.continuous.intervalIntegrable 0 t)
      hh.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
      hh.continuous.continuousAt).add_const _
  have hP : ContDiff ℝ ∞ P := by
    apply contDiff_infty_iff_deriv.mpr
    refine ⟨fun t ↦ (hd t).differentiableAt, ?_⟩
    have heq : deriv P = h := funext fun t ↦ (hd t).deriv
    rwa [heq]
  refine ⟨fun s ↦ P (Real.log s), ?_, ?_⟩
  · intro s
    refine ⟨integral_nonneg fun t ↦ hn t, ?_⟩
    exact setIntegral_le_integral hi (Eventually.of_forall hn)
  · intro s hs
    refine ⟨hP.contDiffAt.comp s (Real.contDiffAt_log.mpr hs.ne'), ?_⟩
    simpa only [div_eq_mul_inv, Function.comp_def] using ((hd (Real.log s)).comp s
      (Real.hasDerivAt_log hs.ne')).deriv

private theorem logEnergy_sign_mul_le (d w c : ℝ) (hw : 0 ≤ w) (hwc : w ≤ c) :
    d / |d| * w ≤ c := by
  have hd : d / |d| ≤ 1 := by
    by_cases h : d = 0
    · simp [h]
    · exact (div_le_one (abs_pos.mpr h)).2 (le_abs_self d)
  exact (mul_le_mul_of_nonneg_right hd hw).trans (by simpa only [one_mul] using hwc)

private theorem logEnergy_curvature_lower (k w c : ℝ) (hw : 0 ≤ w) (hwc : w ≤ c) :
    -(c * |k|) ≤ k * w := by
  have h₁ := mul_le_mul_of_nonneg_right hwc (abs_nonneg k)
  have h₂ := mul_le_mul_of_nonneg_right (neg_abs_le k) hw
  nlinarith

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [CompactSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]

private theorem integral_smooth_weighted_logEnergy_le
    (g : SmoothMetric M) (u : M → ℝ) (lam : ℝ)
    (hu : letI _logEnergyMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      IsEigenfunction u lam)
    (hlam : 0 < lam)
    (hm : letI _logEnergyMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      IsMorse u)
    (hreg : ZeroIsRegular u) (N : ℕ) (hN : (criticalSet u).encard ≤ N)
    (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h)
    (hn : ∀ t, 0 ≤ h t) :
    letI _logEnergyMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let E : M → ℝ := fun x ↦ energy lam (u x) (gradient u x)
    (∫ x, h (Real.log (E x)) * weightedLogEnergyGradient u lam x ^ 2
      ∂riemannianVolume g) ≤
      (4 * Real.pi * (N : ℝ) + 2 * ∫ x, |gaussianCurvature x| ∂riemannianVolume g) *
        ∫ t, h t := by
  classical
  let _logEnergyMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let E : M → ℝ := fun x ↦ energy lam (u x) (gradient u x)
  let v : M → ℝ := fun x ↦ Real.log (E x)
  let A : M → ℝ := weightedLogEnergyGradient u lam
  let c : ℝ := ∫ t, h t
  let S : Finset M := (criticalSet_finite_of_isMorse u hm).toFinset
  obtain ⟨F, hFrange, hF⟩ := logEnergy_test_primitive h hh hc hn
  have hEpos (x : M) : 0 < E x := energy_pos_on_surface hlam hreg x
  have hEc : Continuous E := (energy_contMDiff u hu.1 lam).continuous
  have hFc (x : M) : ContDiffAt ℝ ∞ F (E x) := (hF (E x) (hEpos x)).1
  have hFderiv (x : M) : deriv F (E x) = h (v x) / E x :=
    (hF (E x) (hEpos x)).2
  have hident := integral_weighted_energy_identity g u lam hu hm F hFc
  have heq (x : M) : deriv F (E x) *
      (‖gradient E x‖ ^ 2 / ‖gradient u x‖ ^ 2) = h (v x) * A x ^ 2 := by
    rw [hFderiv]
    change h (v x) / E x * (‖gradient E x‖ ^ 2 / ‖gradient u x‖ ^ 2) =
      h (v x) * weightedLogEnergyGradient u lam x ^ 2
    rw [weightedLogEnergyGradient_sq u lam hlam hreg x]
    change h (v x) / E x * (‖gradient E x‖ ^ 2 / ‖gradient u x‖ ^ 2) =
      h (v x) * (‖gradient E x‖ ^ 2 / (E x * ‖gradient u x‖ ^ 2))
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hident' : (∫ x, h (v x) * A x ^ 2 ∂riemannianVolume g) =
      4 * Real.pi * (∑ p ∈ S,
        (LinearMap.det (hessian u p).toLinearMap / |LinearMap.det (hessian u p).toLinearMap|) *
          F (lam * (u p) ^ 2)) -
      2 * ∫ x, gaussianCurvature x * F (E x) ∂riemannianVolume g := by
    calc
      _ = ∫ x, deriv F (E x) * (‖gradient E x‖ ^ 2 / ‖gradient u x‖ ^ 2)
          ∂riemannianVolume g := integral_congr_ae (Eventually.of_forall fun x ↦ (heq x).symm)
      _ = _ := hident
  have hcard : S.card ≤ N := by
    apply ENat.natCast_le_natCast.mp
    change ((criticalSet_finite_of_isMorse u hm).toFinset.card : ℕ∞) ≤ (N : ℕ∞)
    rwa [← (criticalSet_finite_of_isMorse u hm).encard_eq_coe_toFinset_card]
  have hsum : (∑ p ∈ S,
      (LinearMap.det (hessian u p).toLinearMap / |LinearMap.det (hessian u p).toLinearMap|) *
        F (lam * (u p) ^ 2)) ≤ (N : ℝ) * c := by
    calc
      _ ≤ ∑ p ∈ S, c := Finset.sum_le_sum fun p _ ↦
        logEnergy_sign_mul_le _ _ c (hFrange _).1 (hFrange _).2
      _ = (S.card : ℝ) * c := by simp
      _ ≤ (N : ℝ) * c := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
        (integral_nonneg hn)
  have hW : Continuous (fun x : M ↦ F (E x)) := continuous_iff_continuousAt.mpr
    (fun x ↦ (hFc x).continuousAt.comp (f := E) (x := x) hEc.continuousAt)
  have hKc : Continuous (fun x : M ↦ gaussianCurvature x) :=
    gaussianCurvature_contMDiff.continuous
  have hK : Integrable (fun x : M ↦ gaussianCurvature x * F (E x)) (riemannianVolume g) :=
    (hKc.mul hW).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hKabs : Integrable (fun x : M ↦ |gaussianCurvature x|) (riemannianVolume g) :=
    hKc.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hKlower : -(c * ∫ x, |gaussianCurvature x| ∂riemannianVolume g) ≤
      ∫ x, gaussianCurvature x * F (E x) ∂riemannianVolume g := by
    calc
      _ = ∫ x, -(c * |gaussianCurvature x|) ∂riemannianVolume g := by
        rw [integral_neg, integral_const_mul]
      _ ≤ _ := integral_mono (hKabs.const_mul c).neg hK fun x ↦
        logEnergy_curvature_lower _ _ c (hFrange _).1 (hFrange _).2
  change (∫ x, h (v x) * A x ^ 2 ∂riemannianVolume g) ≤ _
  rw [hident']
  have hs := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 4 * Real.pi by positivity)
  have hk := mul_le_mul_of_nonneg_left hKlower (show (0 : ℝ) ≤ 2 by norm_num)
  calc
    _ ≤ 4 * Real.pi * ((N : ℝ) * c) +
        2 * (c * ∫ x, |gaussianCurvature x| ∂riemannianVolume g) := by linarith
    _ = _ := by dsimp only [c]; ring

/-- Gu–Yau's Proposition 2.3 for every measurable extended nonnegative weight,
with the exact critical-count and curvature constant and the original metric.
The squared weighted length is the actual source density, including its
critical-point totalization; no integrability assumption on the weight is needed. -/
public theorem lintegral_weighted_logEnergy_le
    (g : SmoothMetric M) (u : M → ℝ) (lam : ℝ)
    (hu : letI _logEnergyMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      IsEigenfunction u lam)
    (hlam : 0 < lam)
    (hm : letI _logEnergyMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
        ⟨g.toRiemannianMetric⟩;
      IsMorse u)
    (hreg : ZeroIsRegular u) (N : ℕ) (hN : (criticalSet u).encard ≤ N)
    (h : ℝ → ENNReal) (hh : Measurable h) :
    letI _logEnergyMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let E : M → ℝ := fun x ↦ energy lam (u x) (gradient u x)
    (∫⁻ x, h (Real.log (E x)) * ENNReal.ofReal (weightedLogEnergyGradient u lam x ^ 2)
      ∂riemannianVolume g) ≤
      ENNReal.ofReal (4 * Real.pi * (N : ℝ) +
        2 * ∫ x, |gaussianCurvature x| ∂riemannianVolume g) * ∫⁻ t, h t := by
  let _logEnergyMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let E : M → ℝ := fun x ↦ energy lam (u x) (gradient u x)
  let v : M → ℝ := fun x ↦ Real.log (E x)
  let A : M → ℝ := weightedLogEnergyGradient u lam
  let μ : Measure M := riemannianVolume g
  let C : ℝ := 4 * Real.pi * (N : ℝ) + 2 * ∫ x, |gaussianCurvature x| ∂μ
  let ρ : Measure M := μ.withDensity (fun x ↦ ENNReal.ofReal (A x ^ 2))
  let ν : Measure ℝ := ρ.map v
  have hvc : Continuous v := (energy_contMDiff u hu.1 lam).continuous.log
    (fun x ↦ (energy_pos_on_surface hlam hreg x).ne')
  have hA : Integrable (fun x ↦ A x ^ 2) μ :=
    (memLp_weightedLogEnergyGradient g u hu.1 lam hlam hreg 2).integrable_sq
  have hdens : AEMeasurable (fun x ↦ ENNReal.ofReal (A x ^ 2)) μ :=
    hA.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  let : IsFiniteMeasure ρ := isFiniteMeasure_withDensity (by
    rw [← ofReal_integral_eq_lintegral_ofReal hA (Eventually.of_forall fun x ↦ sq_nonneg (A x))]
    exact ENNReal.ofReal_ne_top)
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  have hν : ν ≤ ENNReal.ofReal C • (volume : Measure ℝ) := by
    apply measure_le_smul_volume_of_smooth_tests ν C hC
    intro f hf hfc hfn
    change (∫ t, f t ∂ρ.map v) ≤ _
    rw [integral_map hvc.measurable.aemeasurable hf.continuous.aestronglyMeasurable]
    rw [integral_withDensity_eq_integral_toReal_smul₀ hdens
      (Eventually.of_forall fun x ↦ ENNReal.ofReal_lt_top) (fun x ↦ f (v x))]
    simpa only [A, v, E, μ, C, ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, mul_comm] using
      integral_smooth_weighted_logEnergy_le g u lam hu hlam hm hreg N hN f hf hfc hfn
  change (∫⁻ x, h (v x) * ENNReal.ofReal (A x ^ 2) ∂μ) ≤
    ENNReal.ofReal C * ∫⁻ t, h t
  calc
    _ = ∫⁻ t, h t ∂ν := by
      rw [lintegral_map hh hvc.measurable]
      have hhρ : AEMeasurable (fun x ↦ h (v x)) ρ := by
        simpa only [Function.comp_def] using (hh.comp hvc.measurable).aemeasurable (μ := ρ)
      rw [lintegral_withDensity_eq_lintegral_mul₀' hdens hhρ]
      simp only [Pi.mul_apply, mul_comm]
    _ ≤ ∫⁻ t, h t ∂(ENNReal.ofReal C • (volume : Measure ℝ)) := lintegral_mono' hν le_rfl
    _ = _ := by rw [lintegral_smul_measure]; rfl

end CriticalPoint
