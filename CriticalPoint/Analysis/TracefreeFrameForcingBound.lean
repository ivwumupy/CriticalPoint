module

public import CriticalPoint.Geometry.TracefreeFrameLocalForm
import CriticalPoint.Geometry.MetricChartUniformBounds
import CriticalPoint.Geometry.MetricChartVolumeIntegral
import CriticalPoint.Analysis.TracefreePairingRegularity

/-!
# Uniform L3 control of the actual tracefree chart forcing

On a compact Hausdorff smooth Borel surface, fix the original smooth metric,
an actual chart and a compact subset K of its target. One positive constant,
chosen before the smooth symmetric tracefree tensor and frame index, bounds
its density-weighted chart forcing in planar L3 on K by its original metric
Hilbert–Schmidt L3 norm for Riemannian volume. The forcing also belongs to L3.
The compact set may be empty.

The actual frame is Hilbert–Schmidt orthonormal. Cauchy–Schwarz in the finite
L2 product of the original tangent fibers therefore bounds each literal frame
component by the tensor's metric length. Choose uniform actual density bounds
`0 < c ≤ ρ ≤ D` on K. Nonnegative chart-volume transport and restriction
monotonicity compare the cubes of the pulled-back length and the global
length; taking cube roots gives the factor `c^(-1/3)`. Multiplication by the
density costs at most D. Smoothness gives restricted measurability, and the
continuous tensor length on the compact surface has finite L3 norm, which
also proves the required forcing membership guard.

The original frame, metric instance, tangent fibers, chart and Riemannian
volume are unchanged. This is the local norm comparison needed by the smooth
dual divergence estimate in Gu–Yau, `critical-points.pdf`, Theorem 3.6, p. 11,
after (3.4); it does not assert the paper's all-exponent elliptic estimate.
-/

public section

open Bundle MeasureTheory Set
open scoped Manifold ContDiff ENNReal

noncomputable section
namespace CriticalPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

private theorem component_norm_le (g : SmoothMetric M) (p : M)
    (φ : TracefreeSmooth g) (i : Fin 2) {z : Plane}
    (hz : z ∈ (extChartAt model p).target) :
    ‖tracefreeChartComponent g p i (endomorphismCoordinate p φ.1) z‖ ≤
      Real.sqrt (tracefreeMassIntegrand g φ φ ((extChartAt model p).symm z)) := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let x := (extChartAt model p).symm z
  let U : PiLp 2 (fun _ : Fin 2 ↦ TangentSpace model x) :=
    WithLp.toLp 2 (fun k ↦ φ.1 x (tracefreeBasis g x k))
  let T : PiLp 2 (fun _ : Fin 2 ↦ TangentSpace model x) :=
    WithLp.toLp 2 (fun k ↦ tracefreeChartFrame g p i x (tracefreeBasis g x k))
  have hT : inner ℝ T T = 1 := by
    change (∑ k, inner ℝ (tracefreeChartFrame g p i x (tracefreeBasis g x k))
      (tracefreeChartFrame g p i x (tracefreeBasis g x k))) = 1
    simpa only [tracefreeChartFrame, ↓reduceIte] using
      ((((Classical.choose_spec (exists_tracefree_local_orthonormal_frame g p)).2
        x ((extChartAt model p).map_target hz)).2.2 (tracefreeBasis g x)).1 i i)
  have hnT : ‖T‖ = 1 := by
    rw [norm_eq_sqrt_real_inner, hT, Real.sqrt_one]
  have hnU : ‖U‖ = Real.sqrt (tracefreeMassIntegrand g φ φ x) := by
    rw [norm_eq_sqrt_real_inner]
    rfl
  rw [tracefreeChartComponent_eq g p i φ hz]
  change ‖inner ℝ U T‖ ≤ _
  simpa only [hnT, hnU, mul_one] using norm_inner_le_norm U T

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

/-- The genuine density-weighted frame forcing has a uniform local L3 bound
by the original tensor's Hilbert–Schmidt L3 norm, with membership included. -/
theorem exists_tracefreeChartForcing_L3_bound (g : SmoothMetric M) (p : M)
    (K : Set Plane) (hK : IsCompact K) (hKt : K ⊆ (extChartAt model p).target) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : TracefreeSmooth g) (i : Fin 2),
      MemLp (tracefreeChartForcing g p φ i) 3 (volume.restrict K) ∧
      eLpNorm (tracefreeChartForcing g p φ i) 3 (volume.restrict K) ≤
        ENNReal.ofReal C *
          eLpNorm (fun x ↦ Real.sqrt (tracefreeMassIntegrand g φ φ x))
            3 (riemannianVolume g) := by
  obtain ⟨c, D, hc, hcD, hbounds⟩ := exists_metricChart_uniformBounds g p K hK hKt
  let a : ℝ := c ^ (1 / 3 : ℝ)
  have ha : 0 < a := Real.rpow_pos_of_pos hc _
  have hD : 0 < D := hc.trans_le hcD
  refine ⟨D * a⁻¹, mul_pos hD (inv_pos.mpr ha), ?_⟩
  intro φ i
  let f : M → ℝ := fun x ↦ Real.sqrt (tracefreeMassIntegrand g φ φ x)
  let u : Plane → ℝ := fun z ↦ f ((extChartAt model p).symm z)
  have hfc : Continuous f := (tracefreeIntegrand_continuous g .mass φ φ).sqrt
  have hfmem : MemLp f 3 (riemannianVolume g) :=
    hfc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hum : AEStronglyMeasurable u (volume.restrict K) :=
    (hfc.comp_continuousOn ((continuousOn_extChartAt_symm (I := model) p).mono hKt)).aestronglyMeasurable
      hK.measurableSet
  have hFm : AEStronglyMeasurable (tracefreeChartForcing g p φ i) (volume.restrict K) :=
    (((tracefreeChart_coefficients_contDiffOn g p).2.2.2 φ i).continuousOn.mono hKt).aestronglyMeasurable
      hK.measurableSet
  have hvolume : (riemannianVolume g).restrict (extChartAt model p).source =
      metricChartVolume g p :=
    (Classical.choose_spec (existsUnique_riemannianVolume g).exists) p
  have hlow : ENNReal.ofReal c * (∫⁻ z in K, ‖u z‖ₑ ^ (3 : ℝ)) ≤
      ∫⁻ x, ‖f x‖ₑ ^ (3 : ℝ) ∂riemannianVolume g := by
    calc
      _ = ∫⁻ z in K, ENNReal.ofReal c * ‖u z‖ₑ ^ (3 : ℝ) :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ∫⁻ z in K, ‖u z‖ₑ ^ (3 : ℝ) * ENNReal.ofReal (metricDensity g p z) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
        simpa only [mul_comm] using
          mul_le_mul_left (ENNReal.ofReal_le_ofReal (hbounds z hz).1) (‖u z‖ₑ ^ (3 : ℝ))
      _ ≤ ∫⁻ z in (extChartAt model p).target,
          ‖u z‖ₑ ^ (3 : ℝ) * ENNReal.ofReal (metricDensity g p z) :=
        lintegral_mono_set hKt
      _ = ∫⁻ x, ‖f x‖ₑ ^ (3 : ℝ) ∂metricChartVolume g p :=
        (lintegral_metricChartVolume g p _ (hfc.measurable.enorm.pow_const (3 : ℝ))).symm
      _ ≤ _ := by
        rw [← hvolume]
        exact lintegral_mono' Measure.restrict_le_self (le_refl _)
  have hlowNorm : ENNReal.ofReal a * eLpNorm u 3 (volume.restrict K) ≤
      eLpNorm f 3 (riemannianVolume g) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hum,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
        hfmem.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat]
    rw [show ENNReal.ofReal a = ENNReal.ofReal c ^ (1 / 3 : ℝ) from
      (ENNReal.ofReal_rpow_of_pos hc).symm,
      ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    exact ENNReal.rpow_le_rpow hlow (by norm_num)
  have huBound : eLpNorm u 3 (volume.restrict K) ≤
      ENNReal.ofReal a⁻¹ * eLpNorm f 3 (riemannianVolume g) := by
    calc
      _ = (ENNReal.ofReal a)⁻¹ *
          (ENNReal.ofReal a * eLpNorm u 3 (volume.restrict K)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr ha).ne'
          ENNReal.ofReal_ne_top, one_mul]
      _ ≤ (ENNReal.ofReal a)⁻¹ * eLpNorm f 3 (riemannianVolume g) :=
        mul_le_mul_right hlowNorm _
      _ = _ := by rw [ENNReal.ofReal_inv_of_pos ha]
  have hmajor : eLpNorm (tracefreeChartForcing g p φ i) 3 (volume.restrict K) ≤
      ENNReal.ofReal D * eLpNorm u 3 (volume.restrict K) := by
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul hFm
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    change ‖metricDensity g p z * tracefreeChartComponent g p i
      (endomorphismCoordinate p φ.1) z‖ ≤ D * ‖Real.sqrt
        (tracefreeMassIntegrand g φ φ ((extChartAt model p).symm z))‖
    rw [norm_mul, Real.norm_of_nonneg
      ((metricDensity_pos_and_contDiffOn g p).1 z (hKt hz)).le,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul (hbounds z hz).2.1 (component_norm_le g p φ i (hKt hz))
      (norm_nonneg _) hD.le
  have hbound : eLpNorm (tracefreeChartForcing g p φ i) 3 (volume.restrict K) ≤
      ENNReal.ofReal (D * a⁻¹) * eLpNorm f 3 (riemannianVolume g) := by
    have h := hmajor.trans (mul_le_mul_right huBound _)
    rwa [← mul_assoc, ← ENNReal.ofReal_mul hD.le] at h
  exact ⟨hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfmem.eLpNorm_lt_top),
    hbound⟩

end CriticalPoint
