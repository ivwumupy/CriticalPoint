module

public import CriticalPoint.Geometry.ChartScalarGradientBound
public import CriticalPoint.Geometry.ChartScalarLocalizationSupport
public import CriticalPoint.Geometry.RiemannianVolume
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import CriticalPoint.Geometry.Gradient
import CriticalPoint.Geometry.MetricChartVolumeIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-exponent Lp bounds for actual surface cutoff localization

On a compact Hausdorff smooth Borel surface, fix its original smooth metric,
an actual chart, and a smooth cutoff whose closed support lies in that chart's
true source. At each finite exponent q≥1, one positive real constant controls
the planar Lq seminorm of the literal chart localization of χ*f by the original
Riemannian Lq seminorm of every measurable f. The localized function is proved
measurable. The same constant bounds its actual Euclidean Fréchet derivative
for every smooth f by the sum of the original scalar and metric-gradient Lq
seminorms. The gradient uses exactly the bundle induced by the supplied metric.
No chart isometry, density comparison, integrability or replacement measure is
assumed. The cutoff need not be nonnegative or bounded by one.

The chart image of the fixed cutoff support is one compact subset of the true
chart target, independent of f. The original Riemannian-volume restriction and
nonnegative chart integration transport the power of every measurable scalar
norm exactly. Positive metric-density bounds on the compact set then give Lq
comparison, including for raw measurable limits. Smoothness supplies global
bounds for χ and its actual metric gradient. The same-metric gradient product
rule and Lq triangle inequality bound grad(χ*f). The genuine chart derivative
estimate and the actual support of this gradient transfer that bound to the
localized Euclidean derivative. Combining the fixed positive constants gives
one finite real constant selected before either class of f is quantified.

Source: metric chart localization in Gu–Yau, `critical-points.pdf`, §4 and the
localization step of Proposition 4.1. This estimate supports passage to original
weak-limit energies; it asserts no additional compactness or energy conclusion.
-/

open Bundle MeasureTheory Set Function Filter
open scoped Manifold ContDiff Topology ENNReal

noncomputable section
namespace CriticalPoint
namespace SurfaceCutoffLocalizationLp

section MeasurableComparison

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]

omit [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] in
private theorem cutoffLocalization_on_target (p : M) (f : M → ℝ) {z : Plane}
    (hz : z ∈ (extChartAt model p).target) :
    chartScalarLocalization p f z = f ((extChartAt model p).symm z) := by
  dsimp only [chartScalarLocalization]
  exact Subtype.val_injective.extend_apply _ _ ⟨z, hz⟩

omit [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] in
private theorem cutoffLocalization_off_target (p : M) (f : M → ℝ) {z : Plane}
    (hz : z ∉ (extChartAt model p).target) : chartScalarLocalization p f z = 0 := by
  dsimp only [chartScalarLocalization]
  refine Function.extend_apply' _ _ _ ?_
  rintro ⟨y, hy⟩
  exact hz (hy ▸ y.property)

omit [IsManifold model ∞ M] in
private theorem cutoffLocalization_measurable (p : M) (f : M → ℝ) (hf : Measurable f) :
    Measurable (chartScalarLocalization p f) := by
  let U : Set Plane := (extChartAt model p).target
  have hU : MeasurableSet U := (isOpen_extChartAt_target (I := model) p).measurableSet
  have hi : Measurable (fun z : U ↦ (extChartAt model p).symm z) :=
    (continuousOn_extChartAt_symm (I := model) p).domRestrict.measurable
  exact (MeasurableEmbedding.subtype_coe hU).measurable_extend (hf.comp hi) measurable_const

omit [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] in
private theorem cutoffLocalization_support (p : M) (f : M → ℝ) (K : Set Plane)
    (hK : (extChartAt model p) '' tsupport f ⊆ K) :
    support (chartScalarLocalization p f) ⊆ K := by
  intro z hz
  have hzU : z ∈ (extChartAt model p).target := by
    by_contra hnot
    exact hz (cutoffLocalization_off_target p f hnot)
  have hfx : f ((extChartAt model p).symm z) ≠ 0 := by
    simpa only [mem_support, cutoffLocalization_on_target p f hzU] using hz
  exact hK ⟨(extChartAt model p).symm z, subset_tsupport f hfx,
    (extChartAt model p).right_inv hzU⟩

variable [CompactSpace M] [T2Space M]

private theorem cutoffLocalization_power_integral (g : SmoothMetric M) (p : M)
    (f : M → ℝ) (hf : Measurable f)
    (hsource : tsupport f ⊆ (extChartAt model p).source) (r : ℝ) (hr : 0 < r) :
    (∫⁻ x, ‖f x‖ₑ ^ r ∂riemannianVolume g) =
      ∫⁻ z : Plane, ‖chartScalarLocalization p f z‖ₑ ^ r *
        ENNReal.ofReal (metricDensity g p z) := by
  have hsupp : support (fun x ↦ ‖f x‖ₑ ^ r) ⊆ (extChartAt model p).source := by
    intro x hx
    apply hsource (subset_tsupport f ?_)
    intro hzero
    apply hx
    simp only [hzero, enorm_zero, ENNReal.zero_rpow_of_pos hr]
  have hloc : (riemannianVolume g).restrict (extChartAt model p).source =
      metricChartVolume g p :=
    (Classical.choose_spec (existsUnique_riemannianVolume g).exists) p
  rw [← setLIntegral_eq_of_support_subset hsupp, hloc,
    lintegral_metricChartVolume g p _ (hf.enorm.pow_const r)]
  calc
    (∫⁻ z in (extChartAt model p).target,
        ‖f ((extChartAt model p).symm z)‖ₑ ^ r *
          ENNReal.ofReal (metricDensity g p z)) =
        ∫⁻ z in (extChartAt model p).target,
          ‖chartScalarLocalization p f z‖ₑ ^ r *
            ENNReal.ofReal (metricDensity g p z) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (isOpen_extChartAt_target (I := model) p).measurableSet]
        with z hz
      rw [cutoffLocalization_on_target p f hz]
    _ = _ := by
      apply setLIntegral_eq_of_support_subset
      intro z hz
      by_contra hnot
      apply hz
      simp only [cutoffLocalization_off_target p f hnot, enorm_zero,
        ENNReal.zero_rpow_of_pos hr, zero_mul]

private theorem cutoffLocalization_density_comparison (g : SmoothMetric M) (p : M)
    (K : Set Plane) (c C : ℝ)
    (hbound : ∀ z ∈ K, c ≤ metricDensity g p z ∧ metricDensity g p z ≤ C)
    (f : M → ℝ) (hf : Measurable f)
    (hsource : tsupport f ⊆ (extChartAt model p).source)
    (hsupport : (extChartAt model p) '' tsupport f ⊆ K)
    (q : ℝ≥0∞) (hq0 : q ≠ 0) (hqtop : q ≠ ⊤) :
    ENNReal.ofReal c ^ (1 / q.toReal) *
        eLpNorm (chartScalarLocalization p f) q (volume : Measure Plane) ≤
      eLpNorm f q (riemannianVolume g) ∧
    eLpNorm f q (riemannianVolume g) ≤
      ENNReal.ofReal C ^ (1 / q.toReal) *
        eLpNorm (chartScalarLocalization p f) q (volume : Measure Plane) := by
  have hr : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
  have hrinv : 0 ≤ 1 / q.toReal := (one_div_pos.mpr hr).le
  let a : Plane → ℝ≥0∞ := fun z ↦ ‖chartScalarLocalization p f z‖ₑ ^ q.toReal
  have hsupp := cutoffLocalization_support p f K hsupport
  have hbounds (z : Plane) :
      ENNReal.ofReal c * a z ≤ a z * ENNReal.ofReal (metricDensity g p z) ∧
      a z * ENNReal.ofReal (metricDensity g p z) ≤ ENNReal.ofReal C * a z := by
    by_cases hz : z ∈ K
    · obtain ⟨hlo, hhi⟩ := hbound z hz
      constructor
      · simpa only [mul_comm] using
          mul_le_mul_left (ENNReal.ofReal_le_ofReal hlo) (a z)
      · simpa only [mul_comm] using
          mul_le_mul_left (ENNReal.ofReal_le_ofReal hhi) (a z)
    · have hfzero : chartScalarLocalization p f z = 0 := by
        by_contra hnonzero
        exact hz (hsupp hnonzero)
      simp only [a, hfzero, enorm_zero, ENNReal.zero_rpow_of_pos hr, mul_zero, zero_mul,
        le_refl, and_self]
  have hlow : ENNReal.ofReal c * (∫⁻ z, a z) ≤
      ∫⁻ z, a z * ENNReal.ofReal (metricDensity g p z) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono (fun z ↦ (hbounds z).1)
  have hhigh : (∫⁻ z, a z * ENNReal.ofReal (metricDensity g p z)) ≤
      ENNReal.ofReal C * ∫⁻ z, a z := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono (fun z ↦ (hbounds z).2)
  have hfm : AEStronglyMeasurable (chartScalarLocalization p f) (volume : Measure Plane) :=
    (cutoffLocalization_measurable p f hf).aestronglyMeasurable
  have hfg : AEStronglyMeasurable f (riemannianVolume g) := hf.aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hqtop hfm,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hqtop hfg,
    cutoffLocalization_power_integral g p f hf hsource q.toReal hr]
  constructor
  · simpa only [ENNReal.mul_rpow_of_nonneg _ _ hrinv] using
      ENNReal.rpow_le_rpow hlow hrinv
  · simpa only [ENNReal.mul_rpow_of_nonneg _ _ hrinv] using
      ENNReal.rpow_le_rpow hhigh hrinv


private theorem measurable_compare (g : SmoothMetric M) (p : M)
    (K : Set Plane) (hK : IsCompact K) (hU : K ⊆ (extChartAt model p).target)
    (q : ℝ≥0∞) (hq0 : q ≠ 0) (hqtop : q ≠ ⊤) :
    ∃ B : ℝ, 0 < B ∧ ∀ f : M → ℝ, Measurable f →
      tsupport f ⊆ (extChartAt model p).source →
      (extChartAt model p) '' tsupport f ⊆ K →
      eLpNorm f q (riemannianVolume g) ≤
          ENNReal.ofReal B * eLpNorm (chartScalarLocalization p f) q (volume : Measure Plane) ∧
      eLpNorm (chartScalarLocalization p f) q (volume : Measure Plane) ≤
          ENNReal.ofReal B * eLpNorm f q (riemannianVolume g) := by
  obtain ⟨c, C, hc, hcC, hbounds⟩ := exists_metricChart_uniformBounds g p K hK hU
  let a : ℝ := c ^ (1 / q.toReal)
  let b : ℝ := C ^ (1 / q.toReal)
  have ha : 0 < a := Real.rpow_pos_of_pos hc _
  have hb : 0 < b := Real.rpow_pos_of_pos (hc.trans_le hcC) _
  refine ⟨max a⁻¹ b, hb.trans_le (le_max_right _ _), ?_⟩
  intro f hf hsource hsupport
  obtain ⟨hlo, hhi⟩ := cutoffLocalization_density_comparison g p K c C
    (fun z hz ↦ ⟨(hbounds z hz).1, (hbounds z hz).2.1⟩)
    f hf hsource hsupport q hq0 hqtop
  rw [ENNReal.ofReal_rpow_of_pos hc] at hlo
  rw [ENNReal.ofReal_rpow_of_pos (hc.trans_le hcC)] at hhi
  change ENNReal.ofReal a * eLpNorm (chartScalarLocalization p f) q (volume : Measure Plane) ≤
    eLpNorm f q (riemannianVolume g) at hlo
  change eLpNorm f q (riemannianVolume g) ≤ ENNReal.ofReal b *
    eLpNorm (chartScalarLocalization p f) q (volume : Measure Plane) at hhi
  constructor
  · exact hhi.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _)
  · have hlower : eLpNorm (chartScalarLocalization p f) q (volume : Measure Plane) ≤
        ENNReal.ofReal a⁻¹ * eLpNorm f q (riemannianVolume g) := by
      calc
        eLpNorm (chartScalarLocalization p f) q (volume : Measure Plane) =
            (ENNReal.ofReal a)⁻¹ * (ENNReal.ofReal a *
              eLpNorm (chartScalarLocalization p f) q (volume : Measure Plane)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr ha).ne'
            ENNReal.ofReal_ne_top, one_mul]
        _ ≤ (ENNReal.ofReal a)⁻¹ * eLpNorm f q (riemannianVolume g) :=
          mul_le_mul_right hlo _
        _ = _ := by rw [ENNReal.ofReal_inv_of_pos ha]
    exact hlower.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _)

end MeasurableComparison

section GradientBounds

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

end GradientBounds

end SurfaceCutoffLocalizationLp

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [CompactSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]

/-- One positive real constant controls the true cutoff localization of every
measurable scalar and the actual localized derivative of every smooth scalar
at a finite exponent q≥1, using the original metric and Riemannian volume. -/
public theorem exists_surface_cutoff_localization_lp_bounds (g : SmoothMetric M) (p : M)
    (χ : M → ℝ) (hχ : ContMDiff model 𝓘(ℝ, ℝ) ∞ χ)
    (hsource : tsupport χ ⊆ (extChartAt model p).source)
    (q : ℝ≥0∞) (hq : 1 ≤ q) (hqtop : q ≠ ⊤) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ C : ℝ, 0 < C ∧
      (∀ f : M → ℝ, Measurable f →
        Measurable (chartScalarLocalization p (fun x ↦ χ x * f x)) ∧
        eLpNorm (chartScalarLocalization p (fun x ↦ χ x * f x)) q volume ≤
          ENNReal.ofReal C * eLpNorm f q (riemannianVolume g)) ∧
      ∀ f : M → ℝ, ContMDiff model 𝓘(ℝ, ℝ) ∞ f →
        eLpNorm (fderiv ℝ (chartScalarLocalization p (fun x ↦ χ x * f x))) q volume ≤
          ENNReal.ofReal C * (eLpNorm f q (riemannianVolume g) +
            eLpNorm (fun x ↦ ‖gradient f x‖) q (riemannianVolume g)) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hq0 : q ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hq)
  have hc : HasCompactSupport χ := HasCompactSupport.of_compactSpace χ
  let K : Set Plane := (extChartAt model p) '' tsupport χ
  obtain ⟨hK, hKtarget, hLocK⟩ := chartScalarLocalization_fixedSupport p χ hc hsource
  obtain ⟨L, hL, hcompare⟩ := SurfaceCutoffLocalizationLp.measurable_compare g p K
    hK hKtarget q hq0 hqtop
  obtain ⟨B, hB, hbound⟩ := exists_chartScalarLocalization_gradient_bound g p K hK hKtarget
  obtain ⟨D, hD, hcutoff⟩ := SurfaceCutoffLocalizationLp.cutoff_gradient_bound χ hχ
  obtain ⟨A, hA⟩ := (isCompact_range hχ.continuous.norm).bddAbove
  let E : ℝ := max 1 A
  have hE : 0 < E := zero_lt_one.trans_le (le_max_left _ _)
  let C : ℝ := L * (E + B * D)
  have hC : 0 < C := mul_pos hL (add_pos hE (mul_pos hB hD))
  have hLE : ENNReal.ofReal L * ENNReal.ofReal E ≤ ENNReal.ofReal C := by
    rw [← ENNReal.ofReal_mul hL.le]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (mul_nonneg hB.le hD.le)) hL.le)
  have hLBD : ENNReal.ofReal L * (ENNReal.ofReal B * ENNReal.ofReal D) ≤
      ENNReal.ofReal C := by
    rw [← ENNReal.ofReal_mul hB.le, ← ENNReal.ofReal_mul hL.le]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left hE.le) hL.le)
  refine ⟨C, hC, ?_, ?_⟩
  · intro f hf
    let u : M → ℝ := fun x ↦ χ x * f x
    have hum : Measurable u := hχ.continuous.measurable.mul hf
    have hus : tsupport u ⊆ tsupport χ := tsupport_mul_subset_left
    have huNorm : eLpNorm u q (riemannianVolume g) ≤
        ENNReal.ofReal E * eLpNorm f q (riemannianVolume g) := by
      apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul hum.aestronglyMeasurable
      filter_upwards [] with x
      change ‖χ x * f x‖ ≤ E * ‖f x‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        ((hA (mem_range_self x)).trans (le_max_right _ _)) (norm_nonneg _)
    refine ⟨SurfaceCutoffLocalizationLp.cutoffLocalization_measurable p u hum, ?_⟩
    calc
      _ ≤ ENNReal.ofReal L * eLpNorm u q (riemannianVolume g) :=
        (hcompare u hum (hus.trans hsource) (Set.image_mono hus)).2
      _ ≤ ENNReal.ofReal L * (ENNReal.ofReal E * eLpNorm f q (riemannianVolume g)) := by gcongr
      _ = (ENNReal.ofReal L * ENNReal.ofReal E) * eLpNorm f q (riemannianVolume g) :=
        (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul_left hLE _
  · intro f hf
    let u : M → ℝ := fun x ↦ χ x * f x
    have hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u := hχ.mul hf
    have hus : tsupport u ⊆ tsupport χ := tsupport_mul_subset_left
    have hgrad := SurfaceCutoffLocalizationLp.localized_gradient_eLpNorm_le p hKtarget hB.le u hu
      (HasCompactSupport.of_compactSpace u) (hus.trans hsource) (hLocK f) (hbound u hu) q
    have hgs : tsupport (fun x ↦ ‖gradient u x‖) ⊆ tsupport χ :=
      (SurfaceCutoffLocalizationLp.gradient_norm_tsupport u).trans hus
    calc
      _ ≤ ENNReal.ofReal B *
          eLpNorm (chartScalarLocalization p (fun x ↦ ‖gradient u x‖)) q volume := hgrad
      _ ≤ ENNReal.ofReal B * (ENNReal.ofReal L *
          eLpNorm (fun x ↦ ‖gradient u x‖) q (riemannianVolume g)) := by
        gcongr
        exact (hcompare _ (SurfaceCutoffLocalizationLp.gradient_norm_continuous u hu).measurable
          (hgs.trans hsource) (Set.image_mono hgs)).2
      _ ≤ ENNReal.ofReal B * (ENNReal.ofReal L * (ENNReal.ofReal D *
          (eLpNorm f q (riemannianVolume g) +
            eLpNorm (fun x ↦ ‖gradient f x‖) q (riemannianVolume g)))) := by
        gcongr
        exact hcutoff f hf q hq _
      _ = (ENNReal.ofReal L * (ENNReal.ofReal B * ENNReal.ofReal D)) *
          (eLpNorm f q (riemannianVolume g) +
            eLpNorm (fun x ↦ ‖gradient f x‖) q (riemannianVolume g)) := by ac_rfl
      _ ≤ _ := mul_le_mul_left hLBD _

end CriticalPoint
