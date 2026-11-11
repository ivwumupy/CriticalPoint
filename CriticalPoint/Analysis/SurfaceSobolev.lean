module

public import CriticalPoint.Geometry.Gradient
public import CriticalPoint.Geometry.RiemannianVolumeFinite
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import CriticalPoint.Analysis.ChartLocalizationLp
import CriticalPoint.Geometry.ChartPartitionOfUnity
import CriticalPoint.Geometry.ChartScalarGradientBound
import CriticalPoint.Geometry.ChartScalarLocalizationSupport
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Tactic.Finiteness
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Genuine compact-surface Sobolev inequality at exponent twelve

For an actual smooth metric on a compact Hausdorff smooth Borel real surface,
one positive real constant bounds the L12 norm of every smooth scalar by the
sum of its L12/7 norm and its actual metric-gradient L12/7 norm. Both seminorms
use the original metric's Riemannian volume. The constant is chosen before the
scalar. No connectedness, nonemptiness, mean-zero condition, chart isometry,
replacement measure, or local/global Sobolev inequality is assumed.

Choose the genuine finite smooth chart partition first. The chart image of each
weight's closed support is compact, lies inside the true chart target, and
contains every localized product's closed support independently of the scalar.
The proved uniform metric bound controls the genuine localized derivative by
the actual gradient; off the fixed support its derivative is zero by the zero
germ. The gradient norm is continuous, and its closed support is contained in
the original function's closed support. Thus the proved density/Lp comparison
applies also to this scalar gradient norm, although the norm need not be smooth.
The actual gradient product rule and compact bounds on each fixed weight and
its gradient give constants independent of the varying scalar.

Native Euclidean Gagliardo–Nirenberg–Sobolev in dimension two, with p=12/7 and
q=12, now bounds each localized product. The finite-sum triangle inequality and
the partition identity give the asserted surface estimate. Only finite
localization constants are converted to real numbers; no seminorm is totalized
by an unjustified real conversion.

Source: the metric Sobolev localization used in Gu–Yau, `critical-points.pdf`,
§2.3 and §4, and Mathlib's `eLpNorm_le_eLpNorm_fderiv_of_eq_inner`. This is the
inhomogeneous Sobolev estimate, not mean-zero Poincaré or Rellich compactness.
-/

public section

open Bundle MeasureTheory Set Function
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section
namespace CriticalPoint
namespace SurfaceSobolev

private theorem euclidean_twelve {u : Plane → ℝ}
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    eLpNorm u 12 volume ≤
      eLpNormLESNormFDerivOfEqInnerConst (volume : Measure Plane) (12 / 7) *
        eLpNorm (fderiv ℝ u) (12 / 7) volume := by
  have h := eLpNorm_le_eLpNorm_fderiv_of_eq_inner (volume : Measure Plane)
    (hu.of_le (by simp)) hc
    (p := (12 / 7 : ℝ≥0)) (p' := (12 : ℝ≥0))
    (by exact_mod_cast (show (1 : ℝ) ≤ 12 / 7 by norm_num))
    (by simp [Plane]) (by norm_num [Plane])
  simpa only [ENNReal.coe_ofNat,
    ENNReal.coe_div (by norm_num : (7 : ℝ≥0) ≠ 0), NNReal.coe_ofNat,
    NNReal.coe_div] using h

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]
  [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

private theorem gradient_norm_continuous (f : M → ℝ)
    (hf : ContMDiff model 𝓘(ℝ, ℝ) ∞ f) :
    Continuous (fun x ↦ ‖gradient f x‖) := by
  have h := gradient_contMDiff f hf
  have hs := (h.inner_bundle h).continuous.sqrt
  simpa only [real_inner_self_eq_norm_sq, Real.sqrt_sq_eq_abs, abs_norm] using hs

omit [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private theorem gradient_product (χ f : M → ℝ)
    (hχ : ContMDiff model 𝓘(ℝ, ℝ) ∞ χ) (hf : ContMDiff model 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    gradient (fun y ↦ χ y * f y) x = χ x • gradient f x + f x • gradient χ x := by
  apply ext_inner_right ℝ
  intro v
  have hprod : inner ℝ (gradient (fun y ↦ χ y * f y) x) v =
      mvfderiv model (fun y ↦ χ y * f y) x v := InnerProductSpace.toDual_symm_apply
  have hχg : inner ℝ (gradient χ x) v = mvfderiv model χ x v :=
    InnerProductSpace.toDual_symm_apply
  have hfg : inner ℝ (gradient f x) v = mvfderiv model f x v :=
    InnerProductSpace.toDual_symm_apply
  rw [hprod, mvfderiv_fun_mul (hχ.mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp))]
  simp only [add_apply, smul_apply, smul_eq_mul,
    inner_add_left, inner_smul_left, RCLike.conj_to_real, hχg, hfg]

private theorem cutoff_gradient_bound [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (χ : M → ℝ) (hχ : ContMDiff model 𝓘(ℝ, ℝ) ∞ χ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (f : M → ℝ), ContMDiff model 𝓘(ℝ, ℝ) ∞ f →
      ∀ (r : ℝ≥0∞), 1 ≤ r → ∀ μ : Measure M,
      eLpNorm (fun x ↦ ‖gradient (fun y ↦ χ y * f y) x‖) r μ ≤
        ENNReal.ofReal B * (eLpNorm f r μ + eLpNorm (fun x ↦ ‖gradient f x‖) r μ) := by
  obtain ⟨A, hA⟩ := (isCompact_range hχ.continuous.norm).bddAbove
  obtain ⟨D, hD⟩ := (isCompact_range (gradient_norm_continuous χ hχ)).bddAbove
  let B : ℝ := max 1 (max A D)
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hAB : A ≤ B := (le_max_left A D).trans (le_max_right _ _)
  have hDB : D ≤ B := (le_max_right A D).trans (le_max_right _ _)
  refine ⟨B, hB, ?_⟩
  intro f hf r hr μ
  have hpoint (x : M) : ‖gradient (fun y ↦ χ y * f y) x‖ ≤
      B * (‖f x‖ + ‖gradient f x‖) := by
    rw [gradient_product χ f hχ hf]
    calc
      ‖χ x • gradient f x + f x • gradient χ x‖ ≤
          ‖χ x‖ * ‖gradient f x‖ + ‖f x‖ * ‖gradient χ x‖ := by
        simpa only [norm_smul] using norm_add_le (χ x • gradient f x) (f x • gradient χ x)
      _ ≤ B * ‖gradient f x‖ + ‖f x‖ * B := by
        gcongr
        · exact (hA (mem_range_self x)).trans hAB
        · exact (hD (mem_range_self x)).trans hDB
      _ = B * (‖f x‖ + ‖gradient f x‖) := by ring
  have hbound := eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    ((gradient_norm_continuous (fun y ↦ χ y * f y) (hχ.mul hf)).aestronglyMeasurable (μ := μ))
    (g := fun x ↦ ‖f x‖ + ‖gradient f x‖) (c := B)
    (Filter.Eventually.of_forall fun x ↦ by
      simpa only [norm_norm,
        Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] using hpoint x) r
  have hsum : eLpNorm (fun x ↦ ‖f x‖ + ‖gradient f x‖) r μ ≤
      eLpNorm f r μ + eLpNorm (fun x ↦ ‖gradient f x‖) r μ := by
    calc
      _ ≤ eLpNorm (fun x ↦ ‖f x‖) r μ + eLpNorm (fun x ↦ ‖gradient f x‖) r μ :=
        eLpNorm_add_le (f := fun x ↦ ‖f x‖) (g := fun x ↦ ‖gradient f x‖) hr
      _ = _ := by rw [eLpNorm_norm f hf.continuous.aestronglyMeasurable]
  exact hbound.trans (by gcongr)

omit [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private theorem gradient_norm_tsupport (u : M → ℝ) :
    tsupport (fun x ↦ ‖gradient u x‖) ⊆ tsupport u := by
  apply closure_minimal ?_ (isClosed_tsupport u)
  intro x hx
  by_contra hn
  have heq : u =ᶠ[𝓝 x] (fun _ : M ↦ (0 : ℝ)) := notMem_tsupport_iff_eventuallyEq.mp hn
  have hd : mfderiv model 𝓘(ℝ, ℝ) u x = 0 := by
    have h := heq.mfderiv_eq (I := model) (I' := 𝓘(ℝ, ℝ))
    rw [mfderiv_const] at h
    simpa using h
  have hdv : mvfderiv model u x = 0 := by
    simp only [mvfderiv, hd, ContinuousLinearMap.comp_zero]
  apply hx
  change ‖(InnerProductSpace.toDual ℝ (TangentSpace model x)).symm
    (mvfderiv model u x)‖ = 0
  rw [(InnerProductSpace.toDual ℝ (TangentSpace model x)).symm.norm_map, hdv, norm_zero]

omit [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private theorem localized_gradient_eLpNorm_le (p : M) {K : Set Plane}
    (hKtarget : K ⊆ (extChartAt model p).target) {B : ℝ} (hB : 0 ≤ B)
    (u : M → ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (hcompact : HasCompactSupport u)
    (hsource : tsupport u ⊆ (extChartAt model p).source)
    (hsupport : tsupport (chartScalarLocalization p u) ⊆ K)
    (hbound : ∀ z ∈ K, ‖fderiv ℝ (chartScalarLocalization p u) z‖ ≤
      B * ‖gradient u ((extChartAt model p).symm z)‖) (r : ℝ≥0∞) :
    eLpNorm (fderiv ℝ (chartScalarLocalization p u)) r volume ≤ ENNReal.ofReal B *
      eLpNorm (chartScalarLocalization p (fun x ↦ ‖gradient u x‖)) r volume := by
  have huLoc := (contDiff_hasCompactSupport_chartScalarLocalization p u hu hcompact hsource).1
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (huLoc.continuous_fderiv (by simp)).aestronglyMeasurable
  filter_upwards [] with z
  by_cases hz : z ∈ K
  · have hval : chartScalarLocalization p (fun x ↦ ‖gradient u x‖) z =
        ‖gradient u ((extChartAt model p).symm z)‖ := by
      dsimp only [chartScalarLocalization]
      exact Subtype.val_injective.extend_apply _ _ ⟨z, hKtarget hz⟩
    rw [hval, norm_norm]
    exact hbound z hz
  · rw [fderiv_of_notMem_tsupport ℝ (fun h ↦ hz (hsupport h)), norm_zero]
    positivity

private theorem local_cutoff_sobolev [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (μ : Measure M) (p : M) (χ : M → ℝ) (hχ : ContMDiff model 𝓘(ℝ, ℝ) ∞ χ)
    (hχsource : tsupport χ ⊆ (extChartAt model p).source)
    (K : Set Plane) (hKtarget : K ⊆ (extChartAt model p).target)
    (hLocK : ∀ f : M → ℝ, tsupport (chartScalarLocalization p (fun x ↦ χ x * f x)) ⊆ K)
    (B : ℝ) (hB : 0 < B)
    (hmetric : ∀ u : M → ℝ, ContMDiff model 𝓘(ℝ, ℝ) ∞ u → ∀ z ∈ K,
      ‖fderiv ℝ (chartScalarLocalization p u) z‖ ≤
        B * ‖gradient u ((extChartAt model p).symm z)‖)
    (A L : ℝ≥0∞) (hA : A ≠ (∞ : ℝ≥0∞)) (hL : L ≠ (∞ : ℝ≥0∞))
    (hforward : ∀ h : M → ℝ, Continuous h → tsupport h ⊆ tsupport χ →
      eLpNorm h 12 μ ≤ A * eLpNorm (chartScalarLocalization p h) 12 volume)
    (hbackward : ∀ h : M → ℝ, Continuous h → tsupport h ⊆ tsupport χ →
      eLpNorm (chartScalarLocalization p h) (12 / 7) volume ≤ L * eLpNorm h (12 / 7) μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : M → ℝ, ContMDiff model 𝓘(ℝ, ℝ) ∞ f →
      eLpNorm (fun x ↦ χ x * f x) 12 μ ≤ ENNReal.ofReal C *
        (eLpNorm f (12 / 7) μ + eLpNorm (fun x ↦ ‖gradient f x‖) (12 / 7) μ) := by
  obtain ⟨D, hD, hcutoff⟩ := cutoff_gradient_bound χ hχ
  let E : ℝ≥0∞ := eLpNormLESNormFDerivOfEqInnerConst (volume : Measure Plane) (12 / 7)
  have hE : E ≠ (∞ : ℝ≥0∞) := ENNReal.coe_ne_top
  let R : ℝ≥0∞ := A * E * ENNReal.ofReal B * L * ENNReal.ofReal D
  have hR : R ≠ (∞ : ℝ≥0∞) := by
    dsimp only [R]
    finiteness
  refine ⟨1 + R.toReal, by positivity, ?_⟩
  intro f hf
  let u : M → ℝ := fun x ↦ χ x * f x
  have hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u := hχ.mul hf
  have huSupp : tsupport u ⊆ tsupport χ := tsupport_mul_subset_left
  have huSource : tsupport u ⊆ (extChartAt model p).source := huSupp.trans hχsource
  have hG : Continuous (fun x ↦ ‖gradient u x‖) := gradient_norm_continuous u hu
  have hGSupport : tsupport (fun x ↦ ‖gradient u x‖) ⊆ tsupport χ :=
    (gradient_norm_tsupport u).trans huSupp
  have huLoc := contDiff_hasCompactSupport_chartScalarLocalization p u hu
    (HasCompactSupport.of_compactSpace u) huSource
  have hDLoc := localized_gradient_eLpNorm_le p hKtarget hB.le u hu
    (HasCompactSupport.of_compactSpace u) huSource (hLocK f) (hmetric u hu) (12 / 7)
  have hp : (1 : ℝ≥0∞) ≤ 12 / 7 := by
    rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]
    norm_num
  have hcut := hcutoff f hf (12 / 7) hp μ
  have hfinal : eLpNorm u 12 μ ≤ R *
      (eLpNorm f (12 / 7) μ + eLpNorm (fun x ↦ ‖gradient f x‖) (12 / 7) μ) := by
    calc
      eLpNorm u 12 μ ≤ A * eLpNorm (chartScalarLocalization p u) 12 volume :=
        hforward u hu.continuous huSupp
      _ ≤ A * (E * eLpNorm (fderiv ℝ (chartScalarLocalization p u)) (12 / 7) volume) := by
        gcongr
        exact euclidean_twelve huLoc.1 huLoc.2.1
      _ ≤ A * (E * (ENNReal.ofReal B *
          eLpNorm (chartScalarLocalization p (fun x ↦ ‖gradient u x‖)) (12 / 7) volume)) := by
        gcongr
      _ ≤ A * (E * (ENNReal.ofReal B * (L * eLpNorm (fun x ↦ ‖gradient u x‖) (12 / 7) μ))) := by
        gcongr
        exact hbackward _ hG hGSupport
      _ ≤ A * (E * (ENNReal.ofReal B * (L * (ENNReal.ofReal D *
          (eLpNorm f (12 / 7) μ + eLpNorm (fun x ↦ ‖gradient f x‖) (12 / 7) μ))))) := by
        gcongr
      _ = _ := by simp only [R, mul_assoc]
  have hfinalConstant : R ≤ ENNReal.ofReal (1 + R.toReal) := by
    calc
      R = ENNReal.ofReal R.toReal := (ENNReal.ofReal_toReal hR).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
  exact hfinal.trans (mul_le_mul_left hfinalConstant _)

omit [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private theorem finite_partition_assembly [MeasurableSpace M] {μ : Measure M}
    {n : ℕ} (χ : Fin n → M → ℝ) (hsum : ∀ x, ∑ i, χ i x = 1)
    (C : Fin n → ℝ) (hC : ∀ i, 0 < C i)
    (hlocal : ∀ i (f : M → ℝ), ContMDiff model 𝓘(ℝ, ℝ) ∞ f →
      eLpNorm (fun x ↦ χ i x * f x) 12 μ ≤
        ENNReal.ofReal (C i) *
          (eLpNorm f (12 / 7) μ + eLpNorm (fun x ↦ ‖gradient f x‖) (12 / 7) μ)) :
    ∃ B : ℝ, 0 < B ∧ ∀ f : M → ℝ, ContMDiff model 𝓘(ℝ, ℝ) ∞ f →
      eLpNorm f 12 μ ≤ ENNReal.ofReal B *
        (eLpNorm f (12 / 7) μ + eLpNorm (fun x ↦ ‖gradient f x‖) (12 / 7) μ) := by
  classical
  have hsumC : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ ↦ (hC i).le
  refine ⟨1 + ∑ i, C i, by positivity, ?_⟩
  intro f hf
  have hdecomp : f = ∑ i, (fun x ↦ χ i x * f x) := by
    funext x
    simp only [Finset.sum_apply, ← Finset.sum_mul, hsum, one_mul]
  calc
    eLpNorm f 12 μ = eLpNorm (∑ i, (fun x ↦ χ i x * f x)) 12 μ := by rw [← hdecomp]
    _ ≤ ∑ i, eLpNorm (fun x ↦ χ i x * f x) 12 μ := eLpNorm_sum_le (by norm_num)
    _ ≤ ∑ i, ENNReal.ofReal (C i) *
        (eLpNorm f (12 / 7) μ + eLpNorm (fun x ↦ ‖gradient f x‖) (12 / 7) μ) :=
      Finset.sum_le_sum fun i _ ↦ hlocal i f hf
    _ = ENNReal.ofReal (∑ i, C i) *
        (eLpNorm f (12 / 7) μ + eLpNorm (fun x ↦ ‖gradient f x‖) (12 / 7) μ) := by
      rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ (hC i).le)]
    _ ≤ _ := by gcongr; linarith

end SurfaceSobolev

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [CompactSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]

/-- One positive constant controls the genuine L12 norm of every smooth scalar
by its L12/7 norm and its original-metric gradient L12/7 norm. -/
theorem surface_sobolev_twelve (g : SmoothMetric M) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ C : ℝ, 0 < C ∧ ∀ f : M → ℝ, ContMDiff model 𝓘(ℝ, ℝ) ∞ f →
      eLpNorm f 12 (riemannianVolume g) ≤ ENNReal.ofReal C *
        (eLpNorm f (12 / 7) (riemannianVolume g) +
          eLpNorm (fun x ↦ ‖gradient f x‖) (12 / 7) (riemannianVolume g)) := by
  classical
  let _surfaceSobolevMetricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨n, p, χ, hχ, _, hc, hs, hsum⟩ := exists_finite_chart_partition (M := M)
  have hlocal : ∀ i : Fin n, ∃ C : ℝ, 0 < C ∧ ∀ f : M → ℝ,
      ContMDiff model 𝓘(ℝ, ℝ) ∞ f →
      eLpNorm (fun x ↦ χ i x * f x) 12 (riemannianVolume g) ≤ ENNReal.ofReal C *
        (eLpNorm f (12 / 7) (riemannianVolume g) +
          eLpNorm (fun x ↦ ‖gradient f x‖) (12 / 7) (riemannianVolume g)) := by
    intro i
    let K : Set Plane := (extChartAt model (p i)) '' tsupport (χ i)
    have hK := chartScalarLocalization_fixedSupport (p i) (χ i) (hc i) (hs i)
    obtain ⟨B, hB, hmetric⟩ := exists_chartScalarLocalization_gradient_bound g (p i) K hK.1 hK.2.1
    obtain ⟨A, _, hforward⟩ := eLpNorm_chartScalarLocalization_compare g (p i) K hK.1 hK.2.1
      12 (by norm_num) (by norm_num)
    obtain ⟨L, _, hbackward⟩ := eLpNorm_chartScalarLocalization_compare g (p i) K hK.1 hK.2.1
      (12 / 7) (by simp) (by finiteness)
    apply SurfaceSobolev.local_cutoff_sobolev (riemannianVolume g) (p i) (χ i) (hχ i)
      (hs i) K hK.2.1 hK.2.2
      B hB hmetric (ENNReal.ofReal A) (ENNReal.ofReal L) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    · intro h hh hsupport
      exact (hforward h hh (hsupport.trans (hs i)) (Set.image_mono hsupport)).1
    · intro h hh hsupport
      exact (hbackward h hh (hsupport.trans (hs i)) (Set.image_mono hsupport)).2
  choose C hC hlocal using hlocal
  exact SurfaceSobolev.finite_partition_assembly χ hsum C hC hlocal

end CriticalPoint
