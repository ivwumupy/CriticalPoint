module

public import CriticalPoint.Geometry.FiniteCriticalWeightedAuxiliaryChartTests
public import CriticalPoint.Analysis.CanonicalWeightedTestStability
import CriticalPoint.Analysis.WeakCovectorLimit
import CriticalPoint.Geometry.SurfaceCutoffLocalizationLp
import CriticalPoint.Geometry.MetricChartUniformBounds

/-!
# Weighted auxiliary limit tests with finite critical sets

The original logarithmic energies may be singular at their finite zero sets.
Genuine weak differentials of their cutoff chart localizations, with a common
L3/2 bound, suffice to pass the weighted auxiliary divergence equation to the
limit. Strong scalar L3 convergence identifies the entire weak derivative
sequence by compact-test density. Finite-critical chart tests supply the actual
source and a uniform L1 error of order one over the square root of the eigenvalue.

The scalar hypotheses are weak identities and norm bounds for the actual
unregularized logarithms. No Morse or regular-value condition is used.
-/

public section
open Bundle Filter MeasureTheory Set
open scoped Manifold ContDiff Topology ENNReal
noncomputable section
namespace CriticalPoint

local instance finiteWeightedLimitEndNormed : NormedAddCommGroup (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance finiteWeightedLimitEndSpace : NormedSpace ℝ (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedSpace

section Localization
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [CompactSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]

omit [IsManifold model ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
private theorem localization_sub (p : M) (f h : M → ℝ) :
    chartScalarLocalization p (f-h)=chartScalarLocalization p f-chartScalarLocalization p h := by
  funext z
  by_cases hz : z∈(extChartAt model p).target
  · have hloc (a : M → ℝ) : chartScalarLocalization p a z=a ((extChartAt model p).symm z) := by
      dsimp only [chartScalarLocalization]
      exact Subtype.val_injective.extend_apply _ _ ⟨z,hz⟩
    simp only [hloc,Pi.sub_apply]
  · have hloc (a : M → ℝ) : chartScalarLocalization p a z=0 := by
      dsimp only [chartScalarLocalization]
      refine Function.extend_apply' _ _ _ ?_
      rintro ⟨y,hy⟩
      exact hz (hy ▸ y.property)
    simp only [hloc,Pi.sub_apply,sub_self]

private theorem localized_strong_Lq (g : SmoothMetric M) (p : M) (χ : M → ℝ)
    (hχ : ContMDiff model 𝓘(ℝ,ℝ) ∞ χ) (hs : tsupport χ⊆(extChartAt model p).source)
    (w : ℕ → M → ℝ) (hw : ∀ n, Measurable (w n)) (f : M → ℝ) (hf : Measurable f)
    {q : ℝ≥0∞} (hq : 1≤q) (hqtop : q≠⊤)
    (hlim : Tendsto (fun n ↦ eLpNorm (w n-f) q (riemannianVolume g)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (chartScalarLocalization p (fun x ↦ χ x*w n x)-
      chartScalarLocalization p (fun x ↦ χ x*f x)) q volume) atTop (𝓝 0) := by
  obtain ⟨C,hC,hscalar,_⟩ := exists_surface_cutoff_localization_lp_bounds g p χ hχ hs q hq hqtop
  have hmajor : Tendsto (fun n ↦ ENNReal.ofReal C*eLpNorm (w n-f) q (riemannianVolume g)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hlim (Or.inr ENNReal.ofReal_ne_top)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmajor (fun _ ↦ bot_le)
  intro n
  have heq : (fun x ↦ χ x*w n x)-(fun x ↦ χ x*f x)=fun x ↦ χ x*(w n x-f x) := by
    funext x
    simp only [Pi.sub_apply]
    ring
  dsimp only
  rw [← localization_sub,heq]
  exact (hscalar (w n-f) ((hw n).sub hf)).2

private theorem strong_L1_of_L3
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (w : ℕ → α → ℝ) (f : α → ℝ)
    (hw : ∀ n, AEStronglyMeasurable (w n) μ) (hf : AEStronglyMeasurable f μ)
    (hlim : Tendsto (fun n ↦ eLpNorm (w n-f) 3 μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (w n-f) 1 μ) atTop (𝓝 0) := by
  let V : ℝ≥0∞ := μ Set.univ^(1-1/3 : ℝ)
  have hV : V≠(∞ : ℝ≥0∞) := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ Set.univ)
  have hmajor : Tendsto (fun n ↦ eLpNorm (w n-f) 3 μ*V) atTop (𝓝 0) := by
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const hlim (Or.inr hV)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmajor (fun _ ↦ bot_le)
  intro n
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ)
    (show (1 : ℝ≥0∞)≤3 by norm_num) ((hw n).sub hf)
  simpa only [ENNReal.toReal_one,ENNReal.toReal_ofNat,div_one] using h

end Localization

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M]

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem compact_projection_bound (g : SmoothMetric M) (p : M)
    (K : Set Plane) (hK : IsCompact K)
    (htarget : K ⊆ (extChartAt model p).target) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ z ∈ K, ∀ C ∈ chartProjectionFiber g p z, ‖C‖ ≤ R := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨c, d, hc, hcd, hmetric⟩ := exists_metricChart_uniformBounds g p K hK htarget
  refine ⟨Real.sqrt (d / c), Real.sqrt_nonneg _, ?_⟩
  intro z hz C hC
  let L := (trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ
    ((extChartAt model p).symm z)
  have hquad (a : Plane) : c * ‖a‖ ^ 2 ≤ ‖L a‖ ^ 2 ∧
      ‖L a‖ ^ 2 ≤ d * ‖a‖ ^ 2 := by
    have h := (hmetric z hz).2.2 a
    change c * ‖a‖ ^ 2 ≤ inner ℝ (L a) (L a) ∧
      inner ℝ (L a) (L a) ≤ d * ‖a‖ ^ 2 at h
    simpa only [real_inner_self_eq_norm_sq] using h
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro a
  have hidem : C (C a) = C a := congrArg (fun T : Plane →L[ℝ] Plane ↦ T a) hC.1
  have hself : inner ℝ (L (C a)) (L (C a)) = inner ℝ (L a) (L (C a)) := by
    have h := hC.2.2 a (C a)
    rwa [hidem] at h
  have hcontract : ‖L (C a)‖ ≤ ‖L a‖ := by
    have hbound := real_inner_le_norm (L a) (L (C a))
    rw [← hself, real_inner_self_eq_norm_sq] at hbound
    nlinarith [norm_nonneg (L (C a)), norm_nonneg (L a)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (div_nonneg (hc.le.trans hcd) hc.le)]
  have hsq : ‖L (C a)‖ ^ 2 ≤ ‖L a‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hcontract 2
  have hh : c * ‖C a‖ ^ 2 ≤ d * ‖a‖ ^ 2 :=
    (hquad (C a)).1.trans (hsq.trans (hquad a).2)
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hc).2
  simpa only [mul_comm] using hh

/-- Strong original scalar and tensor limits preserve the weighted auxiliary
weak divergence tests under finite-critical Lorentzian bounds and genuine weak
cutoff derivatives. The whole derivative sequence converges weakly; no further
subsequence or smooth representative is assumed. -/
public theorem canonical_weak_divergence_tests_of_finite_critical_weighted_auxiliary_limit
    (g : SmoothMetric M) (Dmax : ℝ) (hDmax : 0 ≤ Dmax) :
  letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  ∀ (u : ℕ → M → ℝ) (lam : ℕ → ℝ),
    Tendsto lam atTop atTop →
    (∀ n, 1 ≤ lam n ∧ IsEigenfunction (u n) (lam n) ∧
      (criticalSet (u n)).Finite) →
    (∀ n, let L : M → ℝ := fun x ↦ weightedLogEnergyGradient (u n) (lam n) x ^ 2 /
      (1 + Real.log (energy (lam n) (u n x) (gradient (u n) x)) ^ 2)
      Integrable L (riemannianVolume g) ∧ (∫ x, L x ∂riemannianVolume g) ≤ Dmax) →
  ∀ (v : M → ℝ), Measurable v → MemLp v 3 (riemannianVolume g) →
    Tendsto (fun n ↦ eLpNorm
      ((fun x ↦ Real.log (energy (lam n) (u n x) (gradient (u n) x))) - v)
      3 (riemannianVolume g)) atTop (𝓝 0) →
  ∀ (p : M) (χ : M → ℝ), ContMDiff model 𝓘(ℝ, ℝ) ∞ χ →
    tsupport χ ⊆ (extChartAt model p).source →
  ∀ (Ω : TopologicalSpace.Opens Plane), IsCompact (closure (Ω : Set Plane)) →
    closure (Ω : Set Plane) ⊆ (extChartAt model p).target →
    (∀ z ∈ Ω, χ ((extChartAt model p).symm z) = 1) →
  let V := chartScalarLocalization p (fun x ↦ χ x * v x)
  let W := fun n ↦ chartScalarLocalization p (fun x ↦ χ x *
    Real.log (energy (lam n) (u n x) (gradient (u n) x)))
  ∀ B : ℝ, 0 ≤ B →
    (∀ n, Integrable (W n) volume) →
    (∀ n, eLpNorm (fderiv ℝ (W n)) (3 / 2) volume ≤ ENNReal.ofReal B) →
    (∀ (n : ℕ) (a : Plane) (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤),
      (∫ z, W n z * fderiv ℝ (ψ : Plane → ℝ) z a) =
        -(∫ z, fderiv ℝ (W n) z a * ψ z)) →
  ∀ (G : Plane → Plane), MemLp G (3 / 2) volume →
    (∀ (a : Plane) (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤),
      (∫ z, V z * fderiv ℝ (ψ : Plane → ℝ) z a) =
        -(∫ z, inner ℝ (G z) a * ψ z)) →
  ∀ (A C : Plane → Plane →L[ℝ] Plane),
    MemLp A (3 / 2) (volume.restrict (Ω : Set Plane)) →
    AEStronglyMeasurable C (volume.restrict (Ω : Set Plane)) →
    Tendsto (fun n ↦ eLpNorm
      (endomorphismCoordinate p (weightedAuxiliaryTensor (u n) (lam n)) - A)
      (3 / 2) (volume.restrict (Ω : Set Plane))) atTop (𝓝 0) →
    Tendsto (fun n ↦ eLpNorm
      (endomorphismCoordinate p (gradientProjection (u n)) - C)
      3 (volume.restrict (Ω : Set Plane))) atTop (𝓝 0) →
    (∀ᵐ z ∂volume.restrict (Ω : Set Plane), C z ∈ chartProjectionFiber g p z) →
  let Z := fun z ↦ canonicalMetricGradient g p z (InnerProductSpace.toDual ℝ Plane (G z))
  let D := fun z ↦ (deriv auxiliaryTensorWeight (V z) - auxiliaryTensorWeight (V z)) •
    C z (Z z) - (deriv auxiliaryTensorWeight (V z) / 2) • Z z
  LocallyIntegrableOn D (Ω : Set Plane) volume ∧
    CanonicalWeakDivergenceTests g p Ω A D := by
  let _finiteWeightedMetric : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro u lam hlam hdata hLor v hv hvLp hlim p χ hχ hs Ω hΩc hΩt hχ1
    V W B hB hWi hderivB hweakW G hG hgrad A C hA hCm hAlim hClim hproj
  let w : ℕ → M → ℝ := fun n x ↦ Real.log (energy (lam n) (u n x) (gradient (u n) x))
  have hwm (n : ℕ) : Measurable (w n) :=
    (energy_contMDiff (u n) (hdata n).2.1.1 (lam n)).continuous.measurable.log
  obtain ⟨J, _, hscalar, _⟩ := exists_surface_cutoff_localization_lp_bounds g p χ hχ hs
    3 (by norm_num) (by norm_num)
  have hV : MemLp V 3 volume := (hscalar v hv).2.trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvLp)
  have hWlim : Tendsto (fun n ↦ eLpNorm (W n - V) 3 volume) atTop (𝓝 0) :=
    localized_strong_Lq g p χ hχ hs w hwm v hv (by norm_num) (by norm_num) hlim
  have hWlim1 : Tendsto (fun n ↦ eLpNorm (W n - V) 1 volume) atTop (𝓝 0) :=
    localized_strong_Lq g p χ hχ hs w hwm v hv (by norm_num) (by norm_num)
      (strong_L1_of_L3 (riemannianVolume g) w v (fun n ↦ (hwm n).aestronglyMeasurable)
        hv.aestronglyMeasurable hlim)
  have hweak (i : Fin 2) := weak_covector_components_of_strong_L1
    W V (fun n ↦ fderiv ℝ (W n)) G hWi hweakW ENNReal.ofReal_lt_top hderivB hWlim1 hG hgrad i
  obtain ⟨R, hR, hbound⟩ := compact_projection_bound g p (closure (Ω : Set Plane)) hΩc hΩt
  have hCbound : ∀ᵐ z ∂volume.restrict (Ω : Set Plane), ‖C z‖ ≤ R := by
    filter_upwards [hproj, ae_restrict_mem Ω.isOpen.measurableSet] with z hz hzΩ
    exact hbound z (subset_closure hzΩ) (C z) hz
  let E := fun n z ↦
    (trivializationAt Plane (TangentSpace model : M → Type _) p).continuousLinearMapAt ℝ
      ((extChartAt model p).symm z)
      (auxiliaryDivergenceError (u n) (lam n) ((extChartAt model p).symm z))
  obtain ⟨L, _, hfinite⟩ :=
    exists_weightedAuxiliary_chart_tests_of_lorentzian_estimate g Dmax hDmax
      p χ hχ hs Ω hΩc hΩt hχ1
  have hstage (n : ℕ) := hfinite (u n) (lam n) (hdata n).1 (hdata n).2.1
    (hdata n).2.2 (hLor n).1 (hLor n).2
  have hmajor : Tendsto (fun n ↦ ENNReal.ofReal (L / Real.sqrt (lam n))) atTop (𝓝 0) := by
    have hh := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hlam)).const_mul L
    have he := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hh
    simpa only [Function.comp_def, div_eq_mul_inv, mul_zero, ENNReal.ofReal_zero] using he
  have herror : Tendsto (fun n ↦ eLpNorm (E n) 1 (volume.restrict (Ω : Set Plane))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmajor
      (fun _ ↦ bot_le) (fun n ↦ (hstage n).2.1)
  exact canonical_weak_divergence_tests_weighted_stable_of_weak_differentials g
    p Ω hΩc hΩt W V (fun n ↦ (hWi n).aestronglyMeasurable) hV hWlim
    (fun n ↦ fderiv ℝ (W n)) G hG B hB hderivB
    (fun i φ hφ ↦ (hweak i).2.2 φ hφ)
    (fun n ↦ endomorphismCoordinate p (weightedAuxiliaryTensor (u n) (lam n)))
    (fun n ↦ endomorphismCoordinate p (gradientProjection (u n))) A C hA hCm
    ⟨R, hR, hCbound⟩ hAlim hClim E (fun n ↦ (hstage n).1) herror
    (fun n ↦ (hstage n).2.2)

end CriticalPoint
