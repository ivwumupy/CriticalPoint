module

public import CriticalPoint.Geometry.ChartScalarLocalization
public import CriticalPoint.Geometry.RiemannianVolume
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import CriticalPoint.Geometry.MetricChartUniformBounds
import CriticalPoint.Geometry.MetricChartVolumeIntegral

/-!
# Actual chart localization preserves finite-exponent Lp norms up to constants

On a compact Hausdorff smooth Borel surface with its original smooth metric,
fix a compact subset of an actual chart target. At every finite positive
exponent, a positive real constant compares the genuine Riemannian Lp seminorm
and the planar Lp seminorm of the actual scalar zero-extension in both directions.
The constant is chosen before all continuous functions whose closed support lies
in the true chart source and whose chart image lies in that fixed compact set.
No nonempty or connectedness premise, alternative metric, supplied measure or
norm comparison, or integrability hypothesis is imposed.

The actual metric-density bounds are uniform on the compact set. The proved
source-restriction characterization of Riemannian volume and nonnegative chart
integration transport the power of the norm exactly. Native measurable subtype
extension supplies genuine measurability of the localized scalar. Support gives
zero integrands outside the target and outside the fixed compact set. Integrating
the two pointwise density inequalities and taking the positive reciprocal-exponent
power yields the comparison; the lower density constant is finite and strictly
positive, so its reciprocal can legitimately be used.

Source: the standard metric-chart comparison in Gu–Yau, `critical-points.pdf`,
§4, used in the compact-surface Sobolev and compactness arguments. This is a
localization estimate, not a Sobolev or Poincaré inequality or a final paper theorem.
-/

public section

open Set Function MeasureTheory
open scoped Manifold ENNReal ContDiff

noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]

omit [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] in
private theorem localizationLp_on_target (p : M) (f : M → ℝ) {z : Plane}
    (hz : z ∈ (extChartAt model p).target) :
    chartScalarLocalization p f z = f ((extChartAt model p).symm z) := by
  dsimp only [chartScalarLocalization]
  exact Subtype.val_injective.extend_apply _ _ ⟨z, hz⟩

omit [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] in
private theorem localizationLp_off_target (p : M) (f : M → ℝ) {z : Plane}
    (hz : z ∉ (extChartAt model p).target) : chartScalarLocalization p f z = 0 := by
  dsimp only [chartScalarLocalization]
  refine Function.extend_apply' _ _ _ ?_
  rintro ⟨y, hy⟩
  exact hz (hy ▸ y.property)

omit [IsManifold model ∞ M] in
private theorem localizationLp_measurable (p : M) (f : M → ℝ) (hf : Measurable f) :
    Measurable (chartScalarLocalization p f) := by
  let U : Set Plane := (extChartAt model p).target
  have hU : MeasurableSet U := (isOpen_extChartAt_target (I := model) p).measurableSet
  have hi : Measurable (fun z : U ↦ (extChartAt model p).symm z) :=
    (continuousOn_extChartAt_symm (I := model) p).domRestrict.measurable
  exact (MeasurableEmbedding.subtype_coe hU).measurable_extend (hf.comp hi) measurable_const

omit [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] in
private theorem localizationLp_support (p : M) (f : M → ℝ) (K : Set Plane)
    (hK : (extChartAt model p) '' tsupport f ⊆ K) :
    support (chartScalarLocalization p f) ⊆ K := by
  intro z hz
  have hzU : z ∈ (extChartAt model p).target := by
    by_contra hnot
    exact hz (localizationLp_off_target p f hnot)
  have hfx : f ((extChartAt model p).symm z) ≠ 0 := by
    simpa only [mem_support, localizationLp_on_target p f hzU] using hz
  exact hK ⟨(extChartAt model p).symm z, subset_tsupport f hfx,
    (extChartAt model p).right_inv hzU⟩

variable [CompactSpace M] [T2Space M]

private theorem localizationLp_power_integral (g : SmoothMetric M) (p : M)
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
      rw [localizationLp_on_target p f hz]
    _ = _ := by
      apply setLIntegral_eq_of_support_subset
      intro z hz
      by_contra hnot
      apply hz
      simp only [localizationLp_off_target p f hnot, enorm_zero,
        ENNReal.zero_rpow_of_pos hr, zero_mul]

private theorem localizationLp_density_comparison (g : SmoothMetric M) (p : M)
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
  have hsupp := localizationLp_support p f K hsupport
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
    (localizationLp_measurable p f hf).aestronglyMeasurable
  have hfg : AEStronglyMeasurable f (riemannianVolume g) := hf.aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hqtop hfm,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hqtop hfg,
    localizationLp_power_integral g p f hf hsource q.toReal hr]
  constructor
  · simpa only [ENNReal.mul_rpow_of_nonneg _ _ hrinv] using
      ENNReal.rpow_le_rpow hlow hrinv
  · simpa only [ENNReal.mul_rpow_of_nonneg _ _ hrinv] using
      ENNReal.rpow_le_rpow hhigh hrinv

/-- At every finite positive exponent, one genuine positive constant compares the
actual manifold and planar localization seminorms in both directions. The constant
is selected before every continuous function whose closed support lies inside the
actual chart source and whose chart image lies in the fixed compact set. -/
theorem eLpNorm_chartScalarLocalization_compare (g : SmoothMetric M) (p : M)
    (K : Set Plane) (hK : IsCompact K) (hU : K ⊆ (extChartAt model p).target)
    (q : ℝ≥0∞) (hq0 : q ≠ 0) (hqtop : q ≠ ⊤) :
    ∃ B : ℝ, 0 < B ∧ ∀ f : M → ℝ, Continuous f →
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
  obtain ⟨hlo, hhi⟩ := localizationLp_density_comparison g p K c C
    (fun z hz ↦ ⟨(hbounds z hz).1, (hbounds z hz).2.1⟩)
    f hf.measurable hsource hsupport q hq0 hqtop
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

end CriticalPoint
