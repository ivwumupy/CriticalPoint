module

public import CriticalPoint.Geometry.Surface
public import CriticalPoint.Geometry.RiemannianVolume
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import CriticalPoint.Geometry.Musical
import CriticalPoint.Geometry.MetricChartUniformBounds
import CriticalPoint.Geometry.MetricChartVolumeIntegral
import Mathlib.Tactic.Finiteness
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Metric L3/2 lifts of compact chart covectors

On the original compact Hausdorff smooth Borel surface, a measurable planar
field in L3/2 whose closed support lies in a compact subset of a true chart
target defines a Borel tangent field. The field vanishes off the chart source,
its actual metric norm belongs to L3/2 for `riemannianVolume g`, and its metric
pairing with every tangent vector is the planar pairing with that vector's
canonical chart coordinates. All dependent constructions use literally the
Riemannian bundle `⟨g.toRiemannianMetric⟩` of the supplied smooth metric.

On the source, compose the planar covector with the tangent trivialization and
apply the metric Riesz inverse. Hom-bundle inverse trivialization reconstructs
the covector continuously on the product of the source subtype and the plane.
`innerSL_inverse_contMDiff` gives a continuous metric-dual reconstruction;
composition with the measurable field and extension by the zero section give
Borel measurability, including across the chart boundary.

The compact-chart lower quadratic bound from
`exists_metricChart_uniformBounds` bounds the coordinate map by `1 / sqrt c`.
Riesz isometry and Cauchy–Schwarz then bound the lifted metric norm. The density
upper bound, `lintegral_metricChartVolume`, and the exact original-volume chart
restriction bound its nonnegative 3/2-power integral by a finite multiple of
the planar one. This argument applies to raw measurable fields.

Source: the coordinate identification of Sobolev gradients used in Gu–Yau,
`critical-points.pdf`, Proposition 4.1, p. 12. This module provides the metric
lift for the chart weak-gradient assembly; weak differentiation and the paper's
all-exponent compactness conclusions are separate results.
-/

public section
open Bundle MeasureTheory Set Filter Function
open scoped Manifold ContDiff Topology ENNReal
noncomputable section
namespace CriticalPoint.CompactChartCotangentLift

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

section Metric
variable [RiemannianBundle (TangentSpace model : M → Type _)]

private def liftAt (p x : M) (a : Plane) : TangentSpace model x :=
  (InnerProductSpace.toDual ℝ (TangentSpace model x)).symm
    ((innerSL ℝ a).comp
      ((trivializationAt Plane (TangentSpace model : M → Type _) p).continuousLinearMapAt ℝ x))

private theorem liftAt_pair (p x : M) (a : Plane) (v : TangentSpace model x) :
    inner ℝ (liftAt p x a) v = inner ℝ a
      ((trivializationAt Plane (TangentSpace model : M → Type _) p).continuousLinearMapAt ℝ x v) := by
  exact InnerProductSpace.toDual_symm_apply

private theorem liftAt_zero (p x : M) : liftAt p x 0 = 0 := by
  simp [liftAt]

variable [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

private theorem liftAt_continuous (p : M) :
    Continuous (fun q : (extChartAt model p).source × Plane ↦
      (liftAt p q.1.1 q.2 : TangentBundle model M)) := by
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  let δ := trivializationAt (Plane →L[ℝ] ℝ) (fun x : M ↦ TangentSpace model x →L[ℝ] ℝ) p
  have hbase (x : (extChartAt model p).source) : x.1 ∈ τ.baseSet := by
    simpa only [τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using x.2
  have hbaseD (x : (extChartAt model p).source) : x.1 ∈ δ.baseSet :=
    ⟨hbase x, mem_univ _⟩
  have hcov : Continuous (fun q : (extChartAt model p).source × Plane ↦
      TotalSpace.mk' (Plane →L[ℝ] ℝ) (E := fun x : M ↦ TangentSpace model x →L[ℝ] ℝ)
        q.1.1 (δ.symm q.1.1 (innerSL ℝ q.2))) :=
    δ.continuousOn_symm.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk
        ((innerSL ℝ : Plane →L[ℝ] Plane →L[ℝ] ℝ).continuous.comp continuous_snd))
      (fun q ↦ ⟨hbaseD q.1, mem_univ _⟩)
  have hcov_eq (x : (extChartAt model p).source) (a : Plane) :
      δ.symm x.1 (innerSL ℝ a) = (innerSL ℝ a).comp (τ.continuousLinearMapAt ℝ x.1) := by
    change (Pretrivialization.continuousLinearMap (RingHom.id ℝ) τ
      (trivializationAt ℝ (fun _ : M ↦ ℝ) p)).symm x.1 (innerSL ℝ a) = _
    rw [Pretrivialization.continuousLinearMap_symm_apply' _ _ _ (hbaseD x)]
    ext v
    simp only [ContinuousLinearMap.comp_apply]
    change (Bundle.Trivial.trivialization M ℝ).symmL ℝ x.1 _ = _
    rw [Bundle.Trivial.symmL_trivialization]
    rfl
  simp_rw [hcov_eq] at hcov
  have hm := (innerSL_inverse_contMDiff (M := M)).continuous.comp
    (continuous_subtype_val.comp (continuous_fst (X := (extChartAt model p).source) (Y := Plane)))
  have hh := hm.clm_bundle_apply hcov
  convert hh using 1
  funext q
  apply TotalSpace.ext
  · rfl
  · apply heq_of_eq
    let e : TangentSpace model q.1.1 ≃L[ℝ] (TangentSpace model q.1.1 →L[ℝ] ℝ) :=
      (InnerProductSpace.toDual ℝ (TangentSpace model q.1.1)).toContinuousLinearEquiv
    change e.symm _ = (e : TangentSpace model q.1.1 →L[ℝ] (TangentSpace model q.1.1 →L[ℝ] ℝ)).inverse _
    rw [ContinuousLinearMap.inverse_equiv]
    rfl

private def lift (p : M) (H : Plane → Plane) (x : M) : TangentSpace model x := by
  classical
  exact if x ∈ (extChartAt model p).source then liftAt p x (H (extChartAt model p x)) else 0

private theorem lift_measurable [MeasurableSpace M] [BorelSpace M]
    (p : M) (H : Plane → Plane) (hH : Measurable H) :
    @Measurable M (TangentBundle model M) _ (borel (TangentBundle model M))
      (fun x ↦ (lift p H x : TangentBundle model M)) := by
  classical
  let : MeasurableSpace (TangentBundle model M) := borel _
  let : BorelSpace (TangentBundle model M) := ⟨rfl⟩
  apply measurable_of_restrict_of_restrict_compl
    (isOpen_extChartAt_source (I := model) p).measurableSet
  · have hcoord : Measurable (fun x : (extChartAt model p).source ↦
        H (extChartAt model p x)) :=
      hH.comp (continuousOn_extChartAt (I := model) p).domRestrict.measurable
    have hm := (liftAt_continuous p).measurable.comp (measurable_id.prodMk hcoord)
    convert hm using 1
    funext x
    simp only [Set.domRestrict_apply, lift, ite_eq_left x.property, Function.comp_apply,
      id_eq]
  · have hm := (Trivialization.continuous_zeroSection (F := Plane)
      (E := (TangentSpace model : M → Type _)) ℝ).measurable.comp
      (measurable_subtype_coe (p := fun x ↦ x ∈ (extChartAt model p).sourceᶜ))
    convert hm using 1
    funext x
    simp only [Set.domRestrict_apply, lift, ite_eq_right x.property, Function.comp_apply,
      zeroSection]

private theorem lift_norm_measurable [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle Plane (TangentSpace model : M → Type _)]
    (p : M) (H : Plane → Plane) (hH : Measurable H) :
    Measurable (fun x ↦ ‖lift p H x‖) := by
  let : MeasurableSpace (TangentBundle model M) := borel _
  let : BorelSpace (TangentBundle model M) := ⟨rfl⟩
  have hi : Continuous (fun w : TangentBundle model M ↦ inner ℝ w.2 w.2) :=
    continuous_id.inner_bundle continuous_id
  have hn : Continuous (fun w : TangentBundle model M ↦ ‖w.2‖) := by
    simpa only [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)] using hi.sqrt
  exact hn.measurable.comp (lift_measurable p H hH)

end Metric

private theorem liftAt_bound (g : SmoothMetric M) (p : M) (K : Set Plane)
    (hK : IsCompact K) (hKt : K ⊆ (extChartAt model p).target) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ z ∈ K,
      metricDensity g p z ≤ C ∧ ∀ a : Plane,
        ‖liftAt p ((extChartAt model p).symm z) a‖ ≤ B * ‖a‖ := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨c, C, hc, hcC, hbounds⟩ := exists_metricChart_uniformBounds g p K hK hKt
  let B : ℝ := (Real.sqrt c)⁻¹
  have hcs : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hB : 0 < B := inv_pos.mpr hcs
  refine ⟨B, C, hB, hc.trans_le hcC, ?_⟩
  intro z hz
  refine ⟨(hbounds z hz).2.1, ?_⟩
  intro a
  let x := (extChartAt model p).symm z
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  have hx : x ∈ τ.baseSet := by
    simpa only [τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt model p).map_target (hKt hz)
  have hcoord (v : TangentSpace model x) : ‖τ.continuousLinearMapAt ℝ x v‖ ≤ B * ‖v‖ := by
    have hquad := ((hbounds z hz).2.2 (τ.continuousLinearMapAt ℝ x v)).1
    change c * ‖τ.continuousLinearMapAt ℝ x v‖ ^ 2 ≤
      inner ℝ (τ.symmL ℝ x (τ.continuousLinearMapAt ℝ x v))
        (τ.symmL ℝ x (τ.continuousLinearMapAt ℝ x v)) at hquad
    rw [τ.symmL_continuousLinearMapAt hx, real_inner_self_eq_norm_sq] at hquad
    have hnorm : Real.sqrt c * ‖τ.continuousLinearMapAt ℝ x v‖ ≤ ‖v‖ := by
      apply (sq_le_sq₀ (mul_nonneg hcs.le (norm_nonneg _)) (norm_nonneg _)).mp
      simpa only [mul_pow, Real.sq_sqrt hc.le] using hquad
    calc
      _ = B * (Real.sqrt c * ‖τ.continuousLinearMapAt ℝ x v‖) := by
        dsimp only [B]
        rw [← mul_assoc, inv_mul_cancel₀ hcs.ne', one_mul]
      _ ≤ B * ‖v‖ := mul_le_mul_of_nonneg_left hnorm hB.le
  rw [liftAt, (InnerProductSpace.toDual ℝ (TangentSpace model x)).symm.norm_map]
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hB.le (norm_nonneg a))
  intro v
  change ‖inner ℝ a (τ.continuousLinearMapAt ℝ x v)‖ ≤ _
  calc
    _ ≤ ‖a‖ * ‖τ.continuousLinearMapAt ℝ x v‖ := norm_inner_le_norm _ _
    _ ≤ ‖a‖ * (B * ‖v‖) := mul_le_mul_of_nonneg_left (hcoord v) (norm_nonneg a)
    _ = _ := by ring

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

private theorem lift_memLp (g : SmoothMetric M) (p : M) (K : Set Plane)
    (hK : IsCompact K) (hKt : K ⊆ (extChartAt model p).target)
    (H : Plane → Plane) (hH : Measurable H) (hHLp : MemLp H (3 / 2) volume)
    (hHs : tsupport H ⊆ K) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    MemLp (fun x ↦ ‖lift p H x‖) (3 / 2) (riemannianVolume g) := by
  classical
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  have _continuous : IsContinuousRiemannianBundle Plane (TangentSpace model : M → Type _) :=
    inferInstanceAs (let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
      IsContinuousRiemannianBundle Plane (TangentSpace model : M → Type _))
  let e := extChartAt model p
  let r : ℝ := (3 / 2 : ℝ≥0∞).toReal
  have hq0 : (3 / 2 : ℝ≥0∞) ≠ 0 := by norm_num
  have hqtop : (3 / 2 : ℝ≥0∞) ≠ ⊤ := by finiteness
  have hr : 0 < r := ENNReal.toReal_pos hq0 hqtop
  have hnormm := lift_norm_measurable p H hH
  obtain ⟨B, C, hB, _hC, hbound⟩ := liftAt_bound g p K hK hKt
  let D : ℝ≥0∞ := ENNReal.ofReal B ^ r * ENNReal.ofReal C
  have hD : D < ⊤ := ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg hr.le ENNReal.ofReal_ne_top) ENNReal.ofReal_lt_top
  have hHfinite : (∫⁻ z, ‖H z‖ₑ ^ r ∂volume) < ⊤ :=
    lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hq0 hqtop hHLp
  have hon (z : Plane) (hz : z ∈ e.target) :
      lift p H (e.symm z) = liftAt p (e.symm z) (H z) := by
    dsimp only [lift]
    rw [ite_eq_left (e.map_target hz), e.right_inv hz]
  have hpoint (z : Plane) (hz : z ∈ e.target) :
      ‖‖lift p H (e.symm z)‖‖ₑ ^ r * ENNReal.ofReal (metricDensity g p z) ≤
        D * ‖H z‖ₑ ^ r := by
    rw [hon z hz]
    by_cases hzK : z ∈ K
    · obtain ⟨hρ, hlift⟩ := hbound z hzK
      have hn : ‖‖liftAt p (e.symm z) (H z)‖‖ₑ ≤ ENNReal.ofReal B * ‖H z‖ₑ := by
        simpa only [← ofReal_norm, norm_norm, ENNReal.ofReal_mul hB.le] using
          ENNReal.ofReal_le_ofReal (hlift (H z))
      calc
        _ ≤ (ENNReal.ofReal B * ‖H z‖ₑ) ^ r * ENNReal.ofReal C :=
          mul_le_mul' (ENNReal.rpow_le_rpow hn hr.le) (ENNReal.ofReal_le_ofReal hρ)
        _ = D * ‖H z‖ₑ ^ r := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le]
          dsimp only [D]
          ac_rfl
    · have hzero : H z = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hzK (hHs h))
      simp only [hzero, liftAt_zero, norm_zero, enorm_zero, ENNReal.zero_rpow_of_pos hr,
        zero_mul, mul_zero, le_refl]
  apply (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hq0 hqtop hnormm.aestronglyMeasurable).mpr
  have hsupp : support (fun x ↦ ‖‖lift p H x‖‖ₑ ^ r) ⊆ e.source := by
    intro x hx
    by_contra hxs
    apply hx
    dsimp only [lift]
    rw [ite_eq_right hxs, norm_zero, enorm_zero, ENNReal.zero_rpow_of_pos hr]
  have hrestriction : (riemannianVolume g).restrict e.source = metricChartVolume g p :=
    (Classical.choose_spec (existsUnique_riemannianVolume g).exists) p
  rw [← setLIntegral_eq_of_support_subset hsupp, hrestriction,
    lintegral_metricChartVolume g p _ (hnormm.enorm.pow_const r)]
  calc
    _ ≤ ∫⁻ z in e.target, D * ‖H z‖ₑ ^ r := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (isOpen_extChartAt_target (I := model) p).measurableSet]
        with z hz using hpoint z hz
    _ ≤ ∫⁻ z, D * ‖H z‖ₑ ^ r := setLIntegral_le_lintegral _ _
    _ = D * ∫⁻ z, ‖H z‖ₑ ^ r := lintegral_const_mul' _ _ hD.ne
    _ < ⊤ := ENNReal.mul_lt_top hD hHfinite

end CriticalPoint.CompactChartCotangentLift

namespace CriticalPoint
open CompactChartCotangentLift

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M]

/-- Lift a Borel planar covector field with compact support inside one true chart
by the original metric's Riesz duality, preserving L3/2 for the actual volume. -/
theorem exists_compact_chart_cotangent_lift (g : SmoothMetric M) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩;
    ∀ (p : M) (K : Set Plane), IsCompact K → K ⊆ (extChartAt model p).target →
      ∀ H : Plane → Plane, Measurable H → MemLp H (3 / 2) volume → tsupport H ⊆ K →
      ∃ G : ∀ x : M, TangentSpace model x,
        @Measurable M (TangentBundle model M) _ (borel (TangentBundle model M))
          (fun x ↦ (G x : TangentBundle model M)) ∧
        MemLp (fun x ↦ ‖G x‖) (3 / 2) (riemannianVolume g) ∧
        (∀ x, x ∉ (extChartAt model p).source → G x = 0) ∧
        ∀ x ∈ (extChartAt model p).source, ∀ v : TangentSpace model x,
          inner ℝ (G x) v = inner ℝ (H (extChartAt model p x))
            ((trivializationAt Plane (TangentSpace model : M → Type _) p).continuousLinearMapAt ℝ x v) := by
  classical
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro p K hK hKt H hH hHLp hHs
  refine ⟨lift p H, lift_measurable p H hH, lift_memLp g p K hK hKt H hH hHLp hHs, ?_, ?_⟩
  · intro x hx
    simp only [lift, ite_eq_right hx]
  · intro x hx v
    simp only [lift, ite_eq_left hx, liftAt_pair]

end CriticalPoint
