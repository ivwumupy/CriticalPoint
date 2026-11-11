module

public import CriticalPoint.Asymptotics.FiniteCriticalWeightedAuxiliaryLimitTests
public import CriticalPoint.Geometry.WeightedProjectionLimitAlgebra
import CriticalPoint.Analysis.BoundedTensorProjectionProduct
import CriticalPoint.Analysis.CanonicalWeakDivergence
import CriticalPoint.Geometry.MetricChartUniformBounds
import CriticalPoint.Geometry.SurfaceCutoffLocalizationLp
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Tactic

/-!
# Weak derivative and divergence of a given original projection limit

On the original compact connected Hausdorff smooth Borel surface, consider a
finite-critical eigenfunction sequence with a common Lorentzian energy bound,
and eigenvalues at least one tending to infinity. Assume
its log energies converge strongly in the original-volume L3 space to an L12
scalar `v`, whose literal cutoff chart localization `V` has genuine L3/2 weak
gradient `G`. On a relatively compact true chart patch where the cutoff is one,
let the original raw weighted auxiliary tensors and gradient projections
converge strongly in L3/2 and L3 to `A` and `C`. Assume the genuine L2 weak
jet `K` of `A`, actual projection-fiber membership of `C`, and the limit relation
`C = (1 + V²) • A + id/2`.

The theorem constructs an L3/2 operator-valued weak derivative `H` of `C`, with
`H[a] = (1 + V²) • K[a] + (2*V*inner G a) • A`, and proves the actual balance
`canonicalEndomorphismDivergence C H = -C (canonicalMetricGradient (toDual G))`
almost everywhere. The original smooth metric instance, Levi-Civita operators,
Riemannian volume, and coordinate operator norms are retained throughout.

Compact bounds for the actual metric turn the metric-self-adjoint projection
into a bounded coordinate tensor. Apply the native bounded tensor product rule
to `C - id/2`, then restore the constant tensor using the zero integral of each
compact test derivative. The original weighted auxiliary limit-test theorem
derives weak convergence of the original gradients and vanishing of the error
from genuine weak derivatives of the scalar sequence with a uniform L3/2 bound.
Its tests and the given weak jet identify the
actual divergence of `A`; the proved weighted projection cancellation gives the
divergence of `C`. No limiting balance or weak gradient convergence is assumed.

Source: Gu--Yau, `critical-points.pdf`, Proposition 4.4, p.14, differentiation of
(4.2) and the limit passage in (3.2) yielding (4.3). This local L3/2 result is
used by the original-data projection balance assembly. The paper's assertion
for every exponent between one and two is a separate formalization task.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Bundle Filter MeasureTheory Set
open scoped Manifold ContDiff Topology ENNReal
noncomputable section
namespace CriticalPoint

local instance finiteCriticalProjectionDivergenceEndNormedAddCommGroup :
    NormedAddCommGroup (Plane →L[ℝ] Plane) := ContinuousLinearMap.toNormedAddCommGroup
local instance finiteCriticalProjectionDivergenceEndNormedSpace :
    NormedSpace ℝ (Plane →L[ℝ] Plane) := ContinuousLinearMap.toNormedSpace
local instance finiteCriticalProjectionDivergenceJetNormedAddCommGroup :
    NormedAddCommGroup (Plane →L[ℝ] Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance finiteCriticalProjectionDivergenceJetNormedSpace :
    NormedSpace ℝ (Plane →L[ℝ] Plane →L[ℝ] Plane) := ContinuousLinearMap.toNormedSpace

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

private theorem whole_weak_restrict {Ω : TopologicalSpace.Opens Plane}
    {V : Plane → ℝ} {G : Plane → Plane}
    (hw : ∀ (a : Plane) (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤),
      (∫ z, V z * fderiv ℝ (ψ : Plane → ℝ) z a) =
        -(∫ z, inner ℝ (G z) a * ψ z)) :
    ∀ (a : Plane) (ψ : TestFunction Ω ℝ ⊤),
      (∫ z in (Ω : Set Plane), V z * fderiv ℝ (ψ : Plane → ℝ) z a) =
        -(∫ z in (Ω : Set Plane), inner ℝ (G z) a * ψ z) := by
  intro a ψ
  let φ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤ :=
    ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, by simp⟩
  have hL : (∫ z in (Ω : Set Plane), V z * fderiv ℝ (ψ : Plane → ℝ) z a) =
      ∫ z, V z * fderiv ℝ (ψ : Plane → ℝ) z a := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have hs : z ∉ tsupport (ψ : Plane → ℝ) := fun h ↦ hz (ψ.tsupport_subset h)
    rw [fderiv_of_notMem_tsupport ℝ hs]
    simp
  have hR : (∫ z in (Ω : Set Plane), inner ℝ (G z) a * ψ z) =
      ∫ z, inner ℝ (G z) a * ψ z := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hz (ψ.tsupport_subset h))]
    simp
  rw [hL, hR]
  exact hw a φ

private theorem derivative_test_integral
    {Ω : TopologicalSpace.Opens Plane} (ψ : TestFunction Ω ℝ ⊤) (a : Plane) :
    Integrable (fun z ↦ fderiv ℝ (ψ : Plane → ℝ) z a) volume ∧
      (∫ z in (Ω : Set Plane), fderiv ℝ (ψ : Plane → ℝ) z a) = 0 := by
  let dψ : TestFunction Ω ℝ ⊤ := TestFunction.lineDerivCLM ℝ a ψ
  have hdψ : (dψ : Plane → ℝ) = fun z ↦ fderiv ℝ (ψ : Plane → ℝ) z a := by
    funext z
    change TestFunction.fderivCLM ℝ ⊤ ⊤ ψ z a = _
    rw [TestFunction.fderivCLM_apply_of_le ψ (by simp)]
  have hi : Integrable (fun z ↦ fderiv ℝ (ψ : Plane → ℝ) z a) volume := by
    rw [← hdψ]
    exact dψ.continuous.integrable_of_hasCompactSupport dψ.hasCompactSupport
  refine ⟨hi, ?_⟩
  have hb := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : Plane ↦ (1 : ℝ)) (g := (ψ : Plane → ℝ)) (v := a)
    (by simp) (by simpa only [one_mul] using hi)
    (by simpa only [one_mul] using
      ψ.continuous.integrable_of_hasCompactSupport (μ := volume) ψ.hasCompactSupport)
    (fun _ _ ↦ differentiableAt_const _) (fun z _ ↦ ψ.contDiff.differentiable (by simp) z)
  have heq : (∫ z in (Ω : Set Plane), fderiv ℝ (ψ : Plane → ℝ) z a) =
      ∫ z, fderiv ℝ (ψ : Plane → ℝ) z a := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have hs : z ∉ tsupport (ψ : Plane → ℝ) := fun h ↦ hz (ψ.tsupport_subset h)
    simp [fderiv_of_notMem_tsupport ℝ hs]
  rw [heq]
  simpa using hb

private theorem one_le_threeHalves : (1 : ℝ≥0∞) ≤ 3 / 2 := by
  rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]
  norm_num

/-- Given original scalar, auxiliary-tensor and projection limits have a genuine
L3/2 projection weak derivative with the product formula and the original
canonical divergence balance. All limit inputs are those of Proposition 4.4. -/
public theorem exists_finite_critical_projection_limit_weak_derivative_and_divergence
    (g : SmoothMetric M) (Dmax : ℝ) (hDmax : 0 ≤ Dmax) :
  letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  ∀ (u : ℕ → M → ℝ) (lam : ℕ → ℝ),
    Tendsto lam atTop atTop →
    (∀ n, 1 ≤ lam n ∧ IsEigenfunction (u n) (lam n) ∧
      (criticalSet (u n)).Finite) →
    (∀ n, let L : M → ℝ := fun x ↦ weightedLogEnergyGradient (u n) (lam n) x ^ 2 /
      (1 + Real.log (energy (lam n) (u n x) (gradient (u n) x)) ^ 2)
      Integrable L (riemannianVolume g) ∧ (∫ x, L x ∂riemannianVolume g) ≤ Dmax) →
  ∀ (v : M → ℝ), Measurable v → MemLp v 12 (riemannianVolume g) →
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
  ∀ Bscalar : ℝ, 0 ≤ Bscalar →
    (∀ n, Integrable (W n) volume) →
    (∀ n, eLpNorm (fderiv ℝ (W n)) (3 / 2) volume ≤ ENNReal.ofReal Bscalar) →
    (∀ (n : ℕ) (a : Plane) (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤),
      (∫ z, W n z * fderiv ℝ (ψ : Plane → ℝ) z a) =
        -(∫ z, fderiv ℝ (W n) z a * ψ z)) →
  ∀ (G : Plane → Plane), MemLp G (3 / 2) volume →
    (∀ (a : Plane) (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤),
      (∫ z, V z * fderiv ℝ (ψ : Plane → ℝ) z a) =
        -(∫ z, inner ℝ (G z) a * ψ z)) →
  ∀ (A C : Plane → Plane →L[ℝ] Plane)
    (K : Plane → Plane →L[ℝ] Plane →L[ℝ] Plane),
    MemLp A 2 (volume.restrict (Ω : Set Plane)) →
    MemLp K 2 (volume.restrict (Ω : Set Plane)) →
    AEStronglyMeasurable C (volume.restrict (Ω : Set Plane)) →
    (∀ (ell : (Plane →L[ℝ] Plane) →L[ℝ] ℝ) (a : Plane) (ψ : TestFunction Ω ℝ ⊤),
      (∫ z in (Ω : Set Plane), ell (A z) * fderiv ℝ (ψ : Plane → ℝ) z a) =
        -(∫ z in (Ω : Set Plane), ell (K z a) * ψ z)) →
    Tendsto (fun n ↦ eLpNorm
      (endomorphismCoordinate p (weightedAuxiliaryTensor (u n) (lam n)) - A)
      (3 / 2) (volume.restrict (Ω : Set Plane))) atTop (𝓝 0) →
    Tendsto (fun n ↦ eLpNorm
      (endomorphismCoordinate p (gradientProjection (u n)) - C)
      3 (volume.restrict (Ω : Set Plane))) atTop (𝓝 0) →
    (∀ᵐ z ∂volume.restrict (Ω : Set Plane),
      C z = (1 + V z ^ 2) • A z + (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ Plane) →
    (∀ᵐ z ∂volume.restrict (Ω : Set Plane), C z ∈ chartProjectionFiber g p z) →
  ∃ H : Plane → Plane →L[ℝ] Plane →L[ℝ] Plane,
    MemLp H (3 / 2) (volume.restrict (Ω : Set Plane)) ∧
    (∀ (ell : (Plane →L[ℝ] Plane) →L[ℝ] ℝ) (a : Plane) (ψ : TestFunction Ω ℝ ⊤),
      (∫ z in (Ω : Set Plane), ell (C z) * fderiv ℝ (ψ : Plane → ℝ) z a) =
        -(∫ z in (Ω : Set Plane), ell (H z a) * ψ z)) ∧
    (∀ᵐ z ∂volume.restrict (Ω : Set Plane), ∀ a : Plane,
      H z a = (1 + V z ^ 2) • K z a + (2 * V z * inner ℝ (G z) a) • A z) ∧
    (∀ᵐ z ∂volume.restrict (Ω : Set Plane),
      canonicalEndomorphismDivergence g p z (C z) (H z) =
        -(C z (canonicalMetricGradient g p z ((InnerProductSpace.toDual ℝ Plane) (G z))))) := by
  let _finiteProjectionLimitMetricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  have : IsFiniteMeasure (riemannianVolume g) := isFiniteMeasure_riemannianVolume g
  intro u lam hlam hseq hLor v hv hv12 hvlim p χ hχ hs Ω hΩc hΩt hχ1
  dsimp only
  intro Bscalar hBscalar hWi hderivB hweakW G hG hgrad A C K hA hK hCm hweakA hAlim hClim hrelation hproj
  let V := chartScalarLocalization p (fun x ↦ χ x * v x)
  let μ := (volume : Measure Plane).restrict (Ω : Set Plane)
  have hΩ : (Ω : Set Plane) ⊆ (extChartAt model p).target :=
    subset_closure.trans hΩt
  have hΩfinite : volume (Ω : Set Plane) < ⊤ :=
    (measure_mono subset_closure).trans_lt hΩc.measure_lt_top
  let : IsFiniteMeasure μ := ⟨by simpa only [μ, Measure.restrict_apply_univ] using hΩfinite⟩
  obtain ⟨L, _, hlocal, _⟩ := exists_surface_cutoff_localization_lp_bounds
    g p χ hχ hs 12 (by norm_num) (by norm_num)
  have hV12whole : MemLp V 12 volume := by
    apply lt_of_le_of_lt (hlocal v hv).2
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv12.eLpNorm_lt_top
  have hV12 : MemLp V 12 μ := hV12whole.restrict _
  have hGloc : MemLp G (3 / 2) μ := hG.restrict _
  have hgradloc := whole_weak_restrict (Ω := Ω) hgrad
  let Q : Plane →L[ℝ] Plane := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ Plane
  let B : Plane → Plane →L[ℝ] Plane := fun z ↦ C z - Q
  obtain ⟨R, hR, hbound⟩ := compact_projection_bound g p (closure (Ω : Set Plane)) hΩc hΩt
  have hBbound : ∀ᵐ z ∂μ, ‖B z‖ ≤ R + ‖Q‖ := by
    filter_upwards [hproj, ae_restrict_mem Ω.isOpen.measurableSet] with z hz hzΩ
    exact (norm_sub_le _ _).trans
      (add_le_add (hbound z (subset_closure hzΩ) (C z) hz) le_rfl)
  have hBformula : ∀ᵐ z ∂μ, B z = (1 + V z ^ 2) • A z := by
    filter_upwards [hrelation] with z hz
    exact sub_eq_iff_eq_add.mpr hz
  obtain ⟨hB, hH, hweakB⟩ := bounded_tensor_projection_product_weak_derivative
    hV12 hGloc hA.aestronglyMeasurable hK hgradloc hweakA
    (add_nonneg hR (norm_nonneg Q)) hBbound hBformula
  let H : Plane → Plane →L[ℝ] Plane →L[ℝ] Plane := fun z ↦
    (1 + V z ^ 2) • K z +
      ((2 * V z) • InnerProductSpace.toDual ℝ Plane (G z)).smulRight (A z)
  change MemLp H (3 / 2) μ at hH
  refine ⟨H, hH, ?_, ?_, ?_⟩
  · intro ell a ψ
    let dψ : TestFunction Ω ℝ ⊤ := TestFunction.lineDerivCLM ℝ a ψ
    have hdψ : (dψ : Plane → ℝ) = fun z ↦ fderiv ℝ (ψ : Plane → ℝ) z a := by
      funext z
      change TestFunction.fderivCLM ℝ ⊤ ⊤ ψ z a = _
      rw [TestFunction.fderivCLM_apply_of_le ψ (by simp)]
    have hdtop : MemLp (fun z ↦ fderiv ℝ (ψ : Plane → ℝ) z a) ⊤ μ := by
      rw [← hdψ]
      exact dψ.memLp_top
    have hBi : Integrable (fun z ↦ ell (B z) * fderiv ℝ (ψ : Plane → ℝ) z a) μ :=
      (ell.integrable_comp (hB.integrable one_le_threeHalves)).mul_of_top_left hdtop
    obtain ⟨hdi, hdzero⟩ := derivative_test_integral ψ a
    calc
      _ = ∫ z in (Ω : Set Plane),
          ell (B z) * fderiv ℝ (ψ : Plane → ℝ) z a +
            ell Q * fderiv ℝ (ψ : Plane → ℝ) z a := by
        apply integral_congr_ae
        filter_upwards [] with z
        simp only [B, map_sub]
        ring
      _ = ∫ z in (Ω : Set Plane), ell (B z) * fderiv ℝ (ψ : Plane → ℝ) z a := by
        rw [integral_add hBi ((hdi.integrableOn).const_mul (ell Q)),
          integral_const_mul, hdzero, mul_zero, add_zero]
      _ = _ := hweakB ell a ψ
  · filter_upwards [] with z a
    simp only [H, V, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, InnerProductSpace.toDual_apply_apply,
      smul_eq_mul]
  · have hAle : (3 / 2 : ℝ≥0∞) ≤ 2 := by
      rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]
      norm_num
    obtain ⟨hD, htest⟩ := canonical_weak_divergence_tests_of_finite_critical_weighted_auxiliary_limit
      g Dmax hDmax u lam hlam hseq hLor v hv
      (hv12.mono_exponent (by norm_num)) hvlim p χ hχ hs Ω hΩc hΩt hχ1
      Bscalar hBscalar hWi hderivB hweakW G hG hgrad A C (hA.mono_exponent hAle) hCm hAlim hClim hproj
    have hAint : IntegrableOn A (Ω : Set Plane) volume := hA.integrable (by norm_num)
    have hKint : IntegrableOn K (Ω : Set Plane) volume := hK.integrable (by norm_num)
    have hdiv := canonicalEndomorphismDivergence_eq_of_weak_tests g p hΩ
      (C := A) (H := K) hAint.locallyIntegrableOn hKint.locallyIntegrableOn hD hweakA htest
    filter_upwards [hdiv, hrelation, hproj, ae_restrict_mem Ω.isOpen.measurableSet]
      with z hzdiv hzrel hzproj hzΩ
    have hpositive : (1 : ℝ) + V z ^ 2 ≠ 0 := by positivity
    have hAz : A z = auxiliaryTensorWeight (V z) • (C z - Q) := by
      rw [show C z - Q = (1 + V z ^ 2) • A z from sub_eq_iff_eq_add.mpr hzrel]
      simp only [auxiliaryTensorWeight, smul_smul, inv_mul_cancel₀ hpositive,
        one_smul]
    have hcancel := canonical_projection_balance_of_weighted_balance g p (hΩ hzΩ)
      (V z) (G z) (C z) hzproj (K z)
    dsimp only at hcancel
    change canonicalEndomorphismDivergence g p z (C z) (H z) = _
    have hsub : auxiliaryTensorWeight (V z) •
        (C z - (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ Plane) = A z := hAz.symm
    rw [hsub] at hcancel
    exact hcancel hzdiv

end CriticalPoint
