module

public import CriticalPoint.Geometry.ChartScalarGradientBound
public import CriticalPoint.Geometry.RiemannianVolumeFinite
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Geometry.Manifold.Algebra.Structures
import CriticalPoint.Analysis.RectangleL1Poincare
import CriticalPoint.Geometry.ChartScalarExtension
import CriticalPoint.Geometry.MetricChartVolumeBochner
import CriticalPoint.Geometry.EnergyDifferential
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Actual chart-local L1 Poincare inequality

Every point of a compact Hausdorff smooth Borel surface has an open neighborhood
inside its true chart source and a positive constant, both chosen before the
smooth scalar function, such that its L1 oscillation from some real constant
on that neighborhood is bounded by the global L1 norm of its gradient.
The volume and gradient come from exactly the original smooth metric.
Connectedness, orientability, an eigenfunction equation, and an assumed local
Poincare estimate are not required.

A native smooth bump gives a chart-supported cutoff equal to one on a
neighborhood of a small closed coordinate rectangle. Localization therefore
produces a globally smooth plane function with the original scalar's value and
derivative throughout that rectangle. The canonical real-product to Euclidean
plane equivalence preserves volume, but is not assumed isometric: its actual
operator norm is retained in transporting the proved rectangle L1 inequality.
The actual metric derivative bound and upper/lower chart-density bounds turn
this into the stated geometric estimate. Restricted chart integration is proved
from the genuine chart-volume formula with measurable indicators. Compact
continuity supplies each L1 hypothesis before comparison or integral algebra.

Source: the standard local input to the Sobolev--Poincare inequality used in
Gu--Yau, `critical-points.pdf`, Eq. (2.10). Connected finite-cover assembly is
separate; this module does not claim either final paper theorem.
-/

public section

open Bundle Set MeasureTheory Metric Filter
open scoped Manifold ContDiff Topology

noncomputable section
namespace CriticalPoint

@[expose] def rectangleToPlane : (ℝ × ℝ) ≃L[ℝ] Plane :=
  ((LinearEquiv.finTwoArrow ℝ ℝ).symm.toContinuousLinearEquiv).trans
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm

theorem rectangleToPlane_measurePreserving :
    MeasurePreserving rectangleToPlane (volume : Measure (ℝ × ℝ)) (volume : Measure Plane) := by
  exact (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M]

private theorem integral_chart_compact (g : SmoothMetric M) (p : M) (K : Set Plane)
    (hK : IsCompact K) (hKT : K ⊆ (extChartAt model p).target)
    (h : M → ℝ) (hh : Continuous h) :
    (∫ x in (extChartAt model p).symm '' K, h x ∂riemannianVolume g) =
      ∫ z in K, metricDensity g p z * h ((extChartAt model p).symm z) := by
  classical
  let e := extChartAt model p
  let S : Set M := e.symm '' K
  have hS : IsCompact S := hK.image_of_continuousOn
    ((continuousOn_extChartAt_symm (I := model) p).mono hKT)
  have hSsource : S ⊆ e.source := by
    rintro x ⟨z, hz, rfl⟩
    exact e.map_target (hKT hz)
  have hloc : (riemannianVolume g).restrict e.source = metricChartVolume g p :=
    (Classical.choose_spec (existsUnique_riemannianVolume g).exists) p
  have hhi : Integrable h (riemannianVolume g) :=
    hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hInd : Integrable (S.indicator h) (metricChartVolume g p) := by
    rw [← hloc]
    exact (hhi.indicator hS.measurableSet).restrict
  have htr := (integral_metricChartVolume g p (S.indicator h)
    (hh.measurable.indicator hS.measurableSet) hInd).2
  have hleft : (∫ x, S.indicator h x ∂metricChartVolume g p) =
      ∫ x in S, h x ∂riemannianVolume g := by
    rw [← hloc, integral_indicator hS.measurableSet,
      Measure.restrict_restrict_of_subset hSsource]
  have hT : MeasurableSet e.target := (isOpen_extChartAt_target (I := model) p).measurableSet
  have hright : (∫ z in e.target, metricDensity g p z * S.indicator h (e.symm z)) =
      ∫ z in K, metricDensity g p z * h (e.symm z) := by
    calc
      (∫ z in e.target, metricDensity g p z * S.indicator h (e.symm z)) =
          ∫ z in e.target, K.indicator (fun z ↦ metricDensity g p z * h (e.symm z)) z := by
        apply setIntegral_congr_fun hT
        intro z hz
        dsimp only
        by_cases hzK : z ∈ K
        · have hs : e.symm z ∈ S := ⟨z, hzK, rfl⟩
          rw [indicator_of_mem hs, indicator_of_mem hzK]
        · have hs : e.symm z ∉ S := by
            rintro ⟨w, hw, heq⟩
            apply hzK
            have hwz : w = z := by
              have he := congrArg e heq
              rwa [e.right_inv (hKT hw), e.right_inv hz] at he
            exact hwz ▸ hw
          rw [indicator_of_notMem hs, indicator_of_notMem hzK, mul_zero]
      _ = ∫ z in K, metricDensity g p z * h (e.symm z) := by
        rw [integral_indicator hK.measurableSet,
          Measure.restrict_restrict_of_subset hKT]
  exact hleft.symm.trans (htr.trans hright)

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem chartPoincare_gradient_norm_continuous
    [RiemannianBundle (TangentSpace model : M → Type _)]
    [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]
    (u : M → ℝ) (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) :
    Continuous (fun x ↦ ‖gradient u x‖) := by
  have hs : Continuous (fun x ↦ ‖gradient u x‖ ^ 2) := by
    simpa only [energy, zero_mul, add_zero] using (energy_contMDiff u hu 0).continuous
  simpa only [Real.sqrt_sq (norm_nonneg _)] using hs.sqrt

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [IsManifold model ∞ M] [T2Space M] in
private theorem chartPoincare_localization_value (p : M) (u : M → ℝ) {z : Plane}
    (hz : z ∈ (extChartAt model p).target) :
    chartScalarLocalization p u z = u ((extChartAt model p).symm z) := by
  dsimp only [chartScalarLocalization]
  exact Subtype.val_injective.extend_apply _ _ ⟨z, hz⟩

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
private theorem exists_chartPoincare_rectangle (p : M) :
    ∃ (w : ℝ × ℝ) (r : ℝ) (χ : M → ℝ), 0 < r ∧
      ContMDiff model 𝓘(ℝ, ℝ) ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ (extChartAt model p).source ∧
      rectangleToPlane '' closedBall w r ⊆ (extChartAt model p).target ∧
      rectangleToPlane w = extChartAt model p p ∧
      ∀ (u : M → ℝ) (z : Plane), z ∈ rectangleToPlane '' closedBall w r →
        chartScalarLocalization p (fun x ↦ χ x * u x) =ᶠ[𝓝 z]
          chartScalarLocalization p u := by
  classical
  let e := extChartAt model p
  let z₀ := e p
  obtain ⟨ε, hε, hεT⟩ := Metric.isOpen_iff.mp
    (isOpen_extChartAt_target (I := model) p) z₀ (mem_extChartAt_target (I := model) p)
  let b : ContDiffBump z₀ :=
    { rIn := ε / 4, rOut := ε / 2,
      rIn_pos := by positivity,
      rIn_lt_rOut := by linarith }
  have hbT : tsupport (b : Plane → ℝ) ⊆ e.target := by
    rw [b.tsupport_eq]
    exact (closedBall_subset_ball (half_lt_self hε)).trans hεT
  let χ := chartScalarExtension p (b : Plane → ℝ)
  have hχ := contMDiff_hasCompactSupport_chartScalarExtension p (b : Plane → ℝ)
    b.contDiff b.hasCompactSupport hbT
  let w := rectangleToPlane.symm z₀
  have hw : rectangleToPlane w ∈ ball z₀ b.rIn := by
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact mem_ball_self b.rIn_pos
  obtain ⟨δ, hδ, hδB⟩ := Metric.isOpen_iff.mp
    (isOpen_ball.preimage rectangleToPlane.continuous) w hw
  let r := δ / 2
  have hr : 0 < r := half_pos hδ
  have hR : rectangleToPlane '' closedBall w r ⊆ ball z₀ b.rIn := by
    rintro z ⟨y, hy, rfl⟩
    exact hδB ((closedBall_subset_ball (half_lt_self hδ)) hy)
  have hinnerT : ball z₀ b.rIn ⊆ e.target := by
    rw [b.tsupport_eq] at hbT
    exact (ball_subset_closedBall.trans (closedBall_subset_closedBall b.rIn_lt_rOut.le)).trans hbT
  have hKT := hR.trans hinnerT
  refine ⟨w, r, χ, hr, hχ.1, hχ.2.1, hχ.2.2, hKT,
    ContinuousLinearEquiv.apply_symm_apply _ _, ?_⟩
  intro u z hz
  filter_upwards [(isOpen_extChartAt_target (I := model) p).mem_nhds (hKT hz),
    b.eventuallyEq_one_of_mem_ball (hR hz)] with y hy hby
  rw [chartPoincare_localization_value p _ hy, chartPoincare_localization_value p u hy]
  change χ (e.symm y) * u (e.symm y) = u (e.symm y)
  have hχy : χ (e.symm y) = b y := by
    dsimp only [χ, chartScalarExtension]
    rw [indicator_of_mem (e.map_target hy)]
    dsimp only [Function.comp_apply]
    rw [e.right_inv hy]
  rw [hχy, hby]
  exact one_mul _

private theorem chartPoincare_plane_estimate (w : ℝ × ℝ) (r : ℝ) (hr : 0 < r)
    (f G : Plane → ℝ) (hf : ContDiff ℝ 1 f)
    (hG : ContinuousOn G (rectangleToPlane '' closedBall w r))
    (B : ℝ) (hB : ∀ z ∈ rectangleToPlane '' closedBall w r, ‖fderiv ℝ f z‖ ≤ B * G z) :
    ∃ c : ℝ,
      (∫ z in rectangleToPlane '' closedBall w r, |f z - c|) ≤
        (4 * r * B * ‖rectangleToPlane.toContinuousLinearMap‖) *
          ∫ z in rectangleToPlane '' closedBall w r, G z := by
  let R := closedBall w r
  let F : ℝ × ℝ → ℝ := fun y ↦ f (rectangleToPlane y)
  have hF : ContDiff ℝ 1 F := hf.comp rectangleToPlane.contDiff
  have hR : R = Icc (w.1 - r) (w.1 + r) ×ˢ Icc (w.2 - r) (w.2 + r) := by
    change closedBall (w.1, w.2) r = _
    rw [← closedBall_prod_same, Real.closedBall_eq_Icc, Real.closedBall_eq_Icc]
  let c : ℝ := (∫ y in R, F y) /
    (((w.1 + r) - (w.1 - r)) * ((w.2 + r) - (w.2 - r)))
  have hp := integral_abs_sub_rectangle_average_le
    (show w.1 - r < w.1 + r by linarith)
    (show w.2 - r < w.2 + r by linarith) F hF
  have hlen : ((w.1 + r) - (w.1 - r)) + ((w.2 + r) - (w.2 - r)) = 4 * r := by ring
  have hbase : (∫ y in R, |F y - c|) ≤ (4 * r) * ∫ y in R, ‖fderiv ℝ F y‖ := by
    simpa only [← hR, hlen] using hp
  have hGC : ContinuousOn (fun y ↦ G (rectangleToPlane y)) R :=
    hG.comp rectangleToPlane.continuous.continuousOn (fun y hy ↦ ⟨y, hy, rfl⟩)
  have hGi : IntegrableOn (fun y ↦ G (rectangleToPlane y)) R :=
    hGC.integrableOn_compact (isCompact_closedBall w r)
  have hDi : IntegrableOn (fun y ↦ ‖fderiv ℝ F y‖) R :=
    (hF.continuous_fderiv one_ne_zero).norm.continuousOn.integrableOn_compact
      (isCompact_closedBall w r)
  have hpoint (y : ℝ × ℝ) (hy : y ∈ R) :
      ‖fderiv ℝ F y‖ ≤ (B * ‖rectangleToPlane.toContinuousLinearMap‖) * G (rectangleToPlane y) := by
    have hD : fderiv ℝ F y = (fderiv ℝ f (rectangleToPlane y)).comp
        rectangleToPlane.toContinuousLinearMap := by
      exact ((hf.differentiable one_ne_zero (rectangleToPlane y)).hasFDerivAt.comp y
        rectangleToPlane.hasFDerivAt).fderiv
    rw [hD]
    calc
      ‖(fderiv ℝ f (rectangleToPlane y)).comp rectangleToPlane.toContinuousLinearMap‖ ≤
          ‖fderiv ℝ f (rectangleToPlane y)‖ * ‖rectangleToPlane.toContinuousLinearMap‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (B * G (rectangleToPlane y)) * ‖rectangleToPlane.toContinuousLinearMap‖ :=
        mul_le_mul_of_nonneg_right (hB _ ⟨y, hy, rfl⟩) (norm_nonneg _)
      _ = (B * ‖rectangleToPlane.toContinuousLinearMap‖) * G (rectangleToPlane y) := by ring
  have hInt : (∫ y in R, ‖fderiv ℝ F y‖) ≤
      (B * ‖rectangleToPlane.toContinuousLinearMap‖) * ∫ y in R, G (rectangleToPlane y) := by
    calc
      (∫ y in R, ‖fderiv ℝ F y‖) ≤
          ∫ y in R, (B * ‖rectangleToPlane.toContinuousLinearMap‖) * G (rectangleToPlane y) :=
        setIntegral_mono_on hDi (hGi.const_mul _) isClosed_closedBall.measurableSet hpoint
      _ = _ := integral_const_mul _ _
  refine ⟨c, ?_⟩
  have hL := rectangleToPlane_measurePreserving.setIntegral_image_emb
    rectangleToPlane.toHomeomorph.measurableEmbedding (fun z ↦ |f z - c|) R
  have hRint := rectangleToPlane_measurePreserving.setIntegral_image_emb
    rectangleToPlane.toHomeomorph.measurableEmbedding G R
  rw [hL, hRint]
  change (∫ y in R, |F y - c|) ≤ _
  exact hbase.trans (by
    calc
      (4 * r) * (∫ y in R, ‖fderiv ℝ F y‖) ≤
          (4 * r) * ((B * ‖rectangleToPlane.toContinuousLinearMap‖) *
            ∫ y in R, G (rectangleToPlane y)) := mul_le_mul_of_nonneg_left hInt (by positivity)
      _ = _ := by ring)

/-- Every point has a true chart neighborhood with a uniform local L1
Poincare estimate measured in the original metric and volume. -/
theorem exists_chart_local_l1_poincare (g : SmoothMetric M) (p : M) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ (U : Set M) (C : ℝ), IsOpen U ∧ p ∈ U ∧ U ⊆ (extChartAt model p).source ∧
      0 < C ∧ ∀ (u : M → ℝ), ContMDiff model 𝓘(ℝ, ℝ) ∞ u →
        ∃ c : ℝ, (∫ x in U, |u x - c| ∂riemannianVolume g) ≤
          C * ∫ x, ‖gradient u x‖ ∂riemannianVolume g := by
  classical
  let _ : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨w, r, χ, hr, hχsmooth, hχcompact, hχsource, hKT, hwp, hχgerm⟩ :=
    exists_chartPoincare_rectangle p
  let e := extChartAt model p
  let K : Set Plane := rectangleToPlane '' closedBall w r
  let S : Set M := e.symm '' K
  let U : Set M := e.source ∩ e ⁻¹' (rectangleToPlane '' ball w r)
  have hK : IsCompact K := (isCompact_closedBall w r).image rectangleToPlane.continuous
  have hS : IsCompact S := hK.image_of_continuousOn
    ((continuousOn_extChartAt_symm (I := model) p).mono hKT)
  have hU : IsOpen U := (continuousOn_extChartAt (I := model) p).isOpen_inter_preimage
    (isOpen_extChartAt_source (I := model) p)
    (rectangleToPlane.toHomeomorph.isOpenMap _ isOpen_ball)
  have hpU : p ∈ U := ⟨mem_extChartAt_source p, w, mem_ball_self hr, hwp⟩
  have hUS : U ⊆ S := by
    rintro x ⟨hxS, y, hy, hyx⟩
    refine ⟨e x, ⟨y, ball_subset_closedBall hy, hyx⟩, e.left_inv hxS⟩
  obtain ⟨a, A, ha, haA, hρ⟩ := exists_metricChart_uniformBounds g p K hK hKT
  have hA : 0 < A := ha.trans_le haA
  obtain ⟨B, hBpos, hB⟩ := exists_chartScalarLocalization_gradient_bound g p K hK hKT
  let D : ℝ := 4 * r * B * ‖rectangleToPlane.toContinuousLinearMap‖
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  let C₀ : ℝ := A * D / a
  have hC₀ : 0 ≤ C₀ := div_nonneg (mul_nonneg hA.le hD) ha.le
  refine ⟨U, C₀ + 1, hU, hpU, inter_subset_left, by linarith, ?_⟩
  intro u hu
  let G : M → ℝ := fun x ↦ ‖gradient u x‖
  have hG : Continuous G := chartPoincare_gradient_norm_continuous u hu
  have hGi : Integrable G (riemannianVolume g) :=
    hG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hG0 : ∀ x, 0 ≤ G x := fun x ↦ norm_nonneg _
  have hGcomp : ContinuousOn (fun z ↦ G (e.symm z)) K :=
    hG.continuousOn.comp ((continuousOn_extChartAt_symm (I := model) p).mono hKT)
      (fun _ _ ↦ mem_univ _)
  have hGcompI : IntegrableOn (fun z ↦ G (e.symm z)) K := hGcomp.integrableOn_compact hK
  have hρC : ContinuousOn (metricDensity g p) K :=
    (metricDensity_pos_and_contDiffOn g p).2.continuousOn.mono hKT
  have hρGI : IntegrableOn (fun z ↦ metricDensity g p z * G (e.symm z)) K :=
    (hρC.mul hGcomp).integrableOn_compact hK
  have hχu : ContMDiff model 𝓘(ℝ, ℝ) ∞ (fun x ↦ χ x * u x) := hχsmooth.mul hu
  have hχuSupp : tsupport (fun x ↦ χ x * u x) ⊆ tsupport χ := tsupport_mul_subset_left
  have hχuCompact : HasCompactSupport (fun x ↦ χ x * u x) :=
    hχcompact.of_isClosed_subset (isClosed_tsupport _) hχuSupp
  let F : Plane → ℝ := chartScalarLocalization p (fun x ↦ χ x * u x)
  have hF : ContDiff ℝ 1 F :=
    (contDiff_hasCompactSupport_chartScalarLocalization p (fun x ↦ χ x * u x)
      hχu hχuCompact (hχuSupp.trans hχsource)).1.of_le (by simp)
  have hFvalue (z : Plane) (hz : z ∈ K) : F z = u (e.symm z) :=
    (hχgerm u z hz).eq_of_nhds.trans (chartPoincare_localization_value p u (hKT hz))
  have hFbound (z : Plane) (hz : z ∈ K) : ‖fderiv ℝ F z‖ ≤ B * G (e.symm z) := by
    rw [(hχgerm u z hz).fderiv_eq]
    exact hB u hu z hz
  obtain ⟨c, hc⟩ := chartPoincare_plane_estimate w r hr F (fun z ↦ G (e.symm z))
    hF hGcomp B hFbound
  have hc' : (∫ z in K, |u (e.symm z) - c|) ≤ D * ∫ z in K, G (e.symm z) := by
    convert hc using 1
    apply setIntegral_congr_fun hK.measurableSet
    intro z hz
    dsimp only
    rw [hFvalue z hz]
  let H : M → ℝ := fun x ↦ |u x - c|
  have hH : Continuous H := (hu.continuous.sub continuous_const).abs
  have hHI : Integrable H (riemannianVolume g) :=
    hH.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hHcomp : ContinuousOn (fun z ↦ H (e.symm z)) K :=
    hH.continuousOn.comp ((continuousOn_extChartAt_symm (I := model) p).mono hKT)
      (fun _ _ ↦ mem_univ _)
  have hHcompI : IntegrableOn (fun z ↦ H (e.symm z)) K := hHcomp.integrableOn_compact hK
  have hρHI : IntegrableOn (fun z ↦ metricDensity g p z * H (e.symm z)) K :=
    (hρC.mul hHcomp).integrableOn_compact hK
  have hupper : (∫ z in K, metricDensity g p z * H (e.symm z)) ≤
      A * ∫ z in K, H (e.symm z) := by
    calc
      (∫ z in K, metricDensity g p z * H (e.symm z)) ≤
          ∫ z in K, A * H (e.symm z) := by
        apply setIntegral_mono_on hρHI (hHcompI.const_mul A) hK.measurableSet
        intro z hz
        exact mul_le_mul_of_nonneg_right (hρ z hz).2.1 (abs_nonneg _)
      _ = _ := integral_const_mul _ _
  have hlower : a * (∫ z in K, G (e.symm z)) ≤
      ∫ z in K, metricDensity g p z * G (e.symm z) := by
    calc
      a * (∫ z in K, G (e.symm z)) = ∫ z in K, a * G (e.symm z) :=
        (integral_const_mul _ _).symm
      _ ≤ ∫ z in K, metricDensity g p z * G (e.symm z) := by
        apply setIntegral_mono_on (hGcompI.const_mul a) hρGI hK.measurableSet
        intro z hz
        exact mul_le_mul_of_nonneg_right (hρ z hz).1 (hG0 _)
  have hgradient : (∫ z in K, G (e.symm z)) ≤ (∫ x, G x ∂riemannianVolume g) / a := by
    apply (le_div_iff₀ ha).mpr
    calc
      (∫ z in K, G (e.symm z)) * a = a * (∫ z in K, G (e.symm z)) := mul_comm _ _
      _ ≤ ∫ z in K, metricDensity g p z * G (e.symm z) := hlower
      _ = ∫ x in S, G x ∂riemannianVolume g := (integral_chart_compact g p K hK hKT G hG).symm
      _ ≤ ∫ x, G x ∂riemannianVolume g := setIntegral_le_integral hGi (ae_of_all _ hG0)
  refine ⟨c, ?_⟩
  change (∫ x in U, H x ∂riemannianVolume g) ≤ (C₀ + 1) * ∫ x, G x ∂riemannianVolume g
  calc
    (∫ x in U, H x ∂riemannianVolume g) ≤ ∫ x in S, H x ∂riemannianVolume g :=
      setIntegral_mono_set hHI.restrict (ae_of_all _ (fun _ ↦ abs_nonneg _))
        (ae_of_all _ (fun _ hx ↦ hUS hx))
    _ = ∫ z in K, metricDensity g p z * H (e.symm z) := integral_chart_compact g p K hK hKT H hH
    _ ≤ A * ∫ z in K, H (e.symm z) := hupper
    _ ≤ A * (D * ∫ z in K, G (e.symm z)) := mul_le_mul_of_nonneg_left hc' hA.le
    _ ≤ A * (D * ((∫ x, G x ∂riemannianVolume g) / a)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgradient hD) hA.le
    _ = C₀ * (∫ x, G x ∂riemannianVolume g) := by dsimp only [C₀]; ring
    _ ≤ (C₀ + 1) * ∫ x, G x ∂riemannianVolume g :=
      mul_le_mul_of_nonneg_right (by linarith) (integral_nonneg hG0)

end CriticalPoint
