module

public import CriticalPoint.Asymptotics.OriginalLogEnergyLimit
public import CriticalPoint.Geometry.WeakEndomorphismDivergenceChart
public import CriticalPoint.Geometry.WeightedProjectionDivergenceLp
import CriticalPoint.Geometry.ChartWeakStarProduct
import CriticalPoint.Geometry.WeightedComplementaryLogProduct
public import CriticalPoint.Geometry.EnergyRatioProfileLimit
public import CriticalPoint.Geometry.ChartProjectionFiber
public import CriticalPoint.Geometry.MetricChartUniformBounds
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp

/-!
# Original complementary projections supply the chart limit data

For the normalized original eigenfunction sequence on a compact connected
smooth Borel surface, assume strong L3 convergence of the logarithmic energies
and of the actual gradient projections in a genuine relatively compact chart
patch. This module supplies scalar and complementary-projection L3 convergence,
uniform bounds for the original weighted complementary projections and their
original Levi-Civita divergences, their weak-star limit, and the two canonical
weak divergence identities used in transverse rigidity. The cutoff is smooth,
supported in the true chart source, and equal to one on the patch.

The cutoff localization estimate transports scalar convergence and divergence
bounds with the Riemannian density intact. Uniform bounds for both tangent
frame maps control the existing operator norm; smoothness off the finite
critical sets gives coordinate measurability. Corollary 3.2 at exponent 3/2
bounds the original divergences. Theorem 2.5, combined with the chart weak-star
product theorem and strong projection convergence, identifies the weighted
limit as `(2 / Real.pi) • (id - C)`. Finally the native weak identities for W and
vW transfer to the canonical chart tests. The latter has source `vD - 2PD`,
proved upstream by testing against vX and using equation (4.5).

All constructions use the exact bundle metric `⟨g.toRiemannianMetric⟩`, genuine
Levi-Civita operators, and original Riemannian volume. No limiting divergence
balance is an assumption. This supplies the original-data input to the local
product-limit argument in Proposition 4.5.

Source: Gu–Yau, `critical-points.pdf`, Proposition 4.5, p.15, equations
(4.5)–(4.6), Theorem 2.5, pp.5–6, and Corollary 3.2, pp.8–9. The local frame
and cutoff comparisons follow the same geometric estimates used in
`ProjectionLimitOfCorrection` and `WeightedProjectionDivergence`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Bundle Filter MeasureTheory Set
open scoped Manifold ContDiff Topology ENNReal
noncomputable section
namespace CriticalPoint

local instance originalComplementaryChartEndNormed : NormedAddCommGroup (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance originalComplementaryChartEndSpace : NormedSpace ℝ (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedSpace

private theorem metric_frame_opNorm_bounds
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃L[ℝ] F) {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hquad : ∀ v : F, c * ‖v‖ ^ 2 ≤ ‖e.symm v‖ ^ 2 ∧
      ‖e.symm v‖ ^ 2 ≤ C * ‖v‖ ^ 2) :
    ‖(e.symm : F →L[ℝ] E)‖ ≤ Real.sqrt C ∧
      ‖(e : E →L[ℝ] F)‖ ≤ Real.sqrt c⁻¹ := by
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro v
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hC]
    exact (hquad v).2
  · apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro v
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr hc.le)]
    have h := mul_le_mul_of_nonneg_left (hquad (e v)).1 (inv_nonneg.mpr hc.le)
    simpa only [e.symm_apply_apply, ContinuousLinearEquiv.coe_apply,
      ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] using h

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

private theorem exists_chart_frame_opNorm_bounds (g : SmoothMetric M) (p : M)
    (K : Set Plane) (hK : IsCompact K) (hU : K ⊆ (extChartAt model p).target) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ z ∈ K,
      ‖(trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ
        ((extChartAt model p).symm z)‖ ≤ A ∧
      ‖(trivializationAt Plane (TangentSpace model : M → Type _) p).continuousLinearMapAt ℝ
        ((extChartAt model p).symm z)‖ ≤ B := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨c, C, hc, hcC, hquad⟩ := exists_metricChart_uniformBounds g p K hK hU
  refine ⟨Real.sqrt C, Real.sqrt c⁻¹, Real.sqrt_nonneg _, Real.sqrt_nonneg _, ?_⟩
  intro z hz
  have hx : (extChartAt model p).symm z ∈
      (trivializationAt Plane (TangentSpace model : M → Type _) p).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt model p).map_target (hU hz)
  let e := (trivializationAt Plane (TangentSpace model : M → Type _) p).continuousLinearEquivAt ℝ
    ((extChartAt model p).symm z) hx
  have hq (v : Plane) : c * ‖v‖ ^ 2 ≤ ‖e.symm v‖ ^ 2 ∧
      ‖e.symm v‖ ^ 2 ≤ C * ‖v‖ ^ 2 := by
    have h := (hquad z hz).2.2 v
    change c * ‖v‖ ^ 2 ≤ inner ℝ
      ((trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ
        ((extChartAt model p).symm z) v)
      ((trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ
        ((extChartAt model p).symm z) v) ∧ inner ℝ
      ((trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ
        ((extChartAt model p).symm z) v)
      ((trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ
        ((extChartAt model p).symm z) v) ≤ C * ‖v‖ ^ 2 at h
    simpa only [e, Trivialization.symm_continuousLinearEquivAt_eq,
      real_inner_self_eq_norm_sq] using h
  have h := metric_frame_opNorm_bounds e hc (hc.le.trans hcC) hq
  simpa only [e, Trivialization.coe_continuousLinearEquivAt_eq',
    Trivialization.symm_continuousLinearEquivAt_eq'] using h

omit [IsManifold model ∞ M] in
private theorem scalar_on_target (p : M) (f : M → ℝ) {z : Plane}
    (hz : z ∈ (extChartAt model p).target) :
    chartScalarLocalization p f z = f ((extChartAt model p).symm z) := by
  dsimp only [chartScalarLocalization]
  exact Subtype.val_injective.extend_apply _ _ ⟨z, hz⟩

omit [IsManifold model ∞ M] in
private theorem scalar_sub (p : M) (f h : M → ℝ) :
    chartScalarLocalization p (f - h) =
      chartScalarLocalization p f - chartScalarLocalization p h := by
  funext z
  by_cases hz : z ∈ (extChartAt model p).target
  · simp only [Pi.sub_apply, scalar_on_target p _ hz]
  · have hoff (F : M → ℝ) : chartScalarLocalization p F z = 0 := by
      dsimp only [chartScalarLocalization]
      refine Function.extend_apply' _ _ _ ?_
      rintro ⟨y, hy⟩
      exact hz (hy ▸ y.property)
    simp only [Pi.sub_apply, hoff, sub_self]

private theorem tendsto_restrict {E : Type*} [NormedAddCommGroup E]
    {F : ℕ → Plane → E} {q : ℝ≥0∞} {s : Set Plane}
    (h : Tendsto (fun n ↦ eLpNorm (F n) q volume) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (F n) q (volume.restrict s)) atTop (𝓝 0) := by
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ ↦ bot_le) (fun _ ↦ eLpNorm_mono_measure _ Measure.restrict_le_self)

section Ambient
variable [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]
local instance originalComplementaryChartMetricC1 : IsContMDiffRiemannianBundle model 1 Plane
    (fun x : M ↦ TangentSpace model x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
omit [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private theorem identity_hom_smooth (x : M) :
    ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y
        (ContinuousLinearMap.id ℝ (TangentSpace model y))) x := by
  let t := trivializationAt Plane (TangentSpace model : M → Type _) x
  have hx : x ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  refine (contMDiffAt_hom_bundle _).mpr ⟨contMDiffAt_id, ?_⟩
  apply (contMDiffAt_const (c := ContinuousLinearMap.id ℝ Plane)).congr_of_eventuallyEq
  filter_upwards [t.open_baseSet.mem_nhds hx] with y hy
  rw [ContinuousLinearMap.inCoordinates_eq hy hy]
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]

private theorem complement_hom_smooth (u : M → ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) {x : M} (hx : x ∉ criticalSet u) :
    ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y
        (ContinuousLinearMap.id ℝ (TangentSpace model y) - gradientProjection u y)) x :=
  (identity_hom_smooth x).sub_section (gradientProjection_contMDiffAt u hu hx)

private theorem norm_gradient_smooth (u : M → ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) {x : M} (hx : x ∉ criticalSet u) :
    ContMDiffAt model 𝓘(ℝ, ℝ) ∞ (fun y ↦ ‖gradient u y‖) x := by
  have hg : gradient u x ≠ 0 := fun h ↦ hx ((gradient_eq_zero_iff u x).mp h)
  have hG := gradient_contMDiff u hu x
  have hpos := real_inner_self_pos.mpr hg
  have h := (Real.contDiffAt_sqrt hpos.ne').contMDiffAt.comp x (hG.inner_bundle hG)
  simpa only [Function.comp_def, ← norm_eq_sqrt_real_inner] using h

private theorem weight_smooth (u : M → ℝ) (lam : ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) {x : M} (hx : x ∉ criticalSet u)
    (hEpos : 0 < energy lam (u x) (gradient u x)) :
    ContMDiffAt model 𝓘(ℝ, ℝ) ∞
      (fun y ↦ ‖gradient u y‖ / Real.sqrt (energy lam (u y) (gradient u y))) x :=
  (norm_gradient_smooth u hu hx).div₀
    ((Real.contDiffAt_sqrt hEpos.ne').contMDiffAt.comp x (energy_contMDiff u hu lam x))
    (Real.sqrt_pos.mpr hEpos).ne'

private theorem weightedComplementaryProjection_smooth (u : M → ℝ) (lam : ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) {x : M} (hx : x ∉ criticalSet u)
    (hEpos : 0 < energy lam (u x) (gradient u x)) :
    ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y
        (weightedComplementaryProjection u lam y)) x :=
  (weight_smooth u lam hu hx hEpos).smul_section (complement_hom_smooth u hu hx)

private theorem divergence_weighted_smooth
    (u : M → ℝ) (lam : ℝ) (hu : IsEigenfunction u lam)
    (hlam : 0 < lam) (hreg : ZeroIsRegular u) {x : M} (hx : x ∉ criticalSet u) :
    ContMDiffAt model model.tangent ∞ (fun y ↦
      (endomorphismDivergence (weightedComplementaryProjection u lam) y : TangentBundle model M)) x := by
  let E : M → ℝ := fun y ↦ energy lam (u y) (gradient u y)
  let v : M → ℝ := fun y ↦ Real.log (E y)
  let P : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y :=
    fun y ↦ ContinuousLinearMap.id ℝ (TangentSpace model y) - gradientProjection u y
  have hEpos : 0 < E x := energy_pos_on_surface hlam hreg x
  have hs := (Real.contDiffAt_sqrt hEpos.ne').contMDiffAt.comp x (energy_contMDiff u hu.1 lam x)
  have hr := norm_gradient_smooth u hu.1 hx
  have hrne : ‖gradient u x‖ ≠ 0 := norm_ne_zero_iff.mpr
    (fun h ↦ hx ((gradient_eq_zero_iff u x).mp h))
  have hsne := (Real.sqrt_pos.mpr hEpos).ne'
  have hv := gradient_contMDiff v (log_energy_contMDiff u hu.1 hlam hreg) x
  have hP := complement_hom_smooth u hu.1 hx
  have hQ := gradientProjection_contMDiffAt u hu.1 hx
  have hleft := (hr.div₀ ((contMDiffAt_const (c := (2 : ℝ))).mul hs)
    (mul_ne_zero (by norm_num) hsne)).neg
  have hright := hs.div₀ ((contMDiffAt_const (c := (2 : ℝ))).mul hr)
    (mul_ne_zero (by norm_num) hrne)
  have hform := (hleft.smul_section (hP.clm_bundle_apply hv)).add_section
    (hright.smul_section (hQ.clm_bundle_apply hv))
  apply hform.congr_of_eventuallyEq
  filter_upwards [hr.continuousAt.eventually_ne hrne] with y hy
  have hyreg : y ∉ criticalSet u := by
    intro hc
    exact hy (by rw [(gradient_eq_zero_iff u y).mpr hc, norm_zero])
  exact congrArg (fun z : TangentSpace model y ↦ (z : TangentBundle model M))
    (divergence_weightedComplementaryProjection u lam hu hyreg (energy_pos_on_surface hlam hreg y))

omit [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private theorem coordinate_continuousAt (p : M)
    (U : ∀ x : M,TangentSpace model x →L[ℝ]TangentSpace model x) {z : Plane}
    (hz : z∈(extChartAt model p).target)
    (hU : ContMDiffAt model (model.prod 𝓘(ℝ,Plane →L[ℝ]Plane)) ∞
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ]Plane)
        (E := fun q : M ↦ TangentSpace model q →L[ℝ]TangentSpace model q) y (U y))
        ((extChartAt model p).symm z)) : ContinuousAt (endomorphismCoordinate p U) z := by
  let e := trivializationAt (Plane →L[ℝ]Plane)
    (fun q : M ↦ TangentSpace model q →L[ℝ]TangentSpace model q) p
  have hx : (extChartAt model p).symm z∈e.baseSet := by
    simpa only [e,hom_trivializationAt_baseSet,TangentBundle.trivializationAt_baseSet,
      extChartAt_source,mem_inter_iff,and_self] using (extChartAt model p).map_target hz
  have hc := (e.contMDiffAt_section_iff (IB := model) (n := ∞) hx).mp hU
  have hi := (contMDiffOn_extChartAt_symm (n := ∞) p z hz).contMDiffAt
    ((isOpen_extChartAt_target (I := model) p).mem_nhds hz)
  exact (hc.comp z hi).continuousAt

end Ambient

private theorem ae_noncritical (g : SmoothMetric M) (p : M) (u : M → ℝ)
    (s : Set Plane) (hsm : MeasurableSet s) (hs : s ⊆ (extChartAt model p).target) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    (criticalSet u).Finite →
      ∀ᵐ z ∂volume.restrict s, (extChartAt model p).symm z ∉ criticalSet u := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro hu
  have hbad : (s ∩ (extChartAt model p).symm ⁻¹' criticalSet u).Countable := by
    apply (hu.image (extChartAt model p)).countable.mono
    intro z hz
    exact ⟨(extChartAt model p).symm z, hz.2, (extChartAt model p).right_inv (hs hz.1)⟩
  have hz : volume (s ∩ (extChartAt model p).symm ⁻¹' criticalSet u) = 0 :=
    hbad.measure_zero volume
  apply (ae_restrict_iff' hsm).2
  have hn : ∀ᵐ z ∂(volume : Measure Plane), z ∉ s ∩ (extChartAt model p).symm ⁻¹' criticalSet u :=
    measure_eq_zero_iff_ae_notMem.mp hz
  filter_upwards [hn] with z hz hzs
  exact fun hc ↦ hz ⟨hzs, hc⟩

omit [IsManifold model ∞ M] in
/-- Coordinate measurability follows from continuity outside finitely many
original surface points; inverse-chart injectivity preserves countability. -/
private theorem coordinate_measurable_off_finite {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] (p : M) (S : Set M) (hS : S.Finite)
    (F : Plane → E)
    (hF : ∀ z ∈ (extChartAt model p).target, (extChartAt model p).symm z ∉ S →
      ContinuousAt F z) :
    Measurable (fun z : (extChartAt model p).target ↦ F z) := by
  let U := (extChartAt model p).target
  let bad : Set U := {z | (extChartAt model p).symm z ∈ S}
  have hi : Function.Injective (fun z : U ↦ (extChartAt model p).symm z) := by
    intro z w hzw
    apply Subtype.ext
    simpa only [(extChartAt model p).right_inv z.property,
      (extChartAt model p).right_inv w.property] using congrArg (extChartAt model p) hzw
  have hbad : bad.Countable := hS.countable.preimage hi
  apply ContinuousOn.measurable_of_countable_compl (s := badᶜ) _
    (by simpa only [compl_compl])
  intro z hz
  exact ((hF z z.property hz).comp continuous_subtype_val.continuousAt).continuousWithinAt

omit [IsManifold model ∞ M] in
private theorem coordinate_aestronglyMeasurable_off_finite {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (p : M) (S : Set M) (hS : S.Finite) (Ω : TopologicalSpace.Opens Plane)
    (hΩ : (Ω : Set Plane) ⊆ (extChartAt model p).target) (F : Plane → E)
    (hF : ∀ z ∈ (extChartAt model p).target, (extChartAt model p).symm z ∉ S →
      ContinuousAt F z) : AEStronglyMeasurable F (volume.restrict (Ω : Set Plane)) := by
  have h := aemeasurable_restrict_of_measurable_subtype (μ := (volume : Measure Plane))
    (isOpen_extChartAt_target (I := model) p).measurableSet
    (coordinate_measurable_off_finite p S hS F hF)
  exact h.aestronglyMeasurable.mono_measure (Measure.restrict_mono hΩ le_rfl)

section AmbientMore
variable [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]

private theorem norm_section_continuousAt (Z : ∀ y : M, TangentSpace model y) {x : M}
    (hZ : ContMDiffAt model model.tangent ∞ (fun y ↦ (Z y : TangentBundle model M)) x) :
    ContinuousAt (fun y ↦ ‖Z y‖) x := by
  have h := (hZ.inner_bundle hZ).continuousAt.sqrt
  simpa only [← norm_eq_sqrt_real_inner] using h

omit [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private theorem vector_coordinate_continuousAt (p : M) (Z : ∀ y : M, TangentSpace model y)
    {z : Plane} (hz : z ∈ (extChartAt model p).target)
    (hZ : ContMDiffAt model model.tangent ∞ (fun y ↦ (Z y : TangentBundle model M))
      ((extChartAt model p).symm z)) :
    ContinuousAt (fun w ↦ (trivializationAt Plane (TangentSpace model : M → Type _) p).continuousLinearMapAt ℝ ((extChartAt model p).symm w) (Z ((extChartAt model p).symm w))) z := by
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  have hx : (extChartAt model p).symm z ∈ τ.baseSet := by
    simpa only [τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt model p).map_target hz
  have hc := (τ.contMDiffAt_section_iff (IB := model) (n := ∞) hx).mp hZ
  have hi := (contMDiffOn_extChartAt_symm (n := ∞) p z hz).contMDiffAt
    ((isOpen_extChartAt_target (I := model) p).mem_nhds hz)
  apply (hc.comp z hi).continuousAt.congr_of_eventuallyEq
  filter_upwards [(isOpen_extChartAt_target (I := model) p).mem_nhds hz] with w hw
  have hwτ : (extChartAt model p).symm w ∈ τ.baseSet := by
    simpa only [τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt model p).map_target hw
  exact Trivialization.continuousLinearMapAt_apply_of_mem ℝ τ hwτ _

omit [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private theorem coordinate_complement (p : M) (u : M → ℝ) {z : Plane}
    (hz : z ∈ (extChartAt model p).target) :
    endomorphismCoordinate p
      (fun x ↦ ContinuousLinearMap.id ℝ (TangentSpace model x) - gradientProjection u x) z =
        ContinuousLinearMap.id ℝ Plane - endomorphismCoordinate p (gradientProjection u) z := by
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  have hx : (extChartAt model p).symm z ∈ τ.baseSet := by
    simpa only [τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt model p).map_target hz
  ext w : 1
  change τ.continuousLinearMapAt ℝ ((extChartAt model p).symm z)
    ((ContinuousLinearMap.id ℝ (TangentSpace model ((extChartAt model p).symm z)) -
      gradientProjection u ((extChartAt model p).symm z))
      (τ.symmL ℝ ((extChartAt model p).symm z) w)) = _
  simp only [sub_apply, ContinuousLinearMap.id_apply, map_sub]
  rw [τ.continuousLinearMapAt_symmL (R := ℝ) hx]
  rfl

omit [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private theorem coordinate_weighted (p : M) (u : M → ℝ) (lam : ℝ) {z : Plane}
    (hz : z ∈ (extChartAt model p).target) :
    endomorphismCoordinate p (weightedComplementaryProjection u lam) z =
      (‖gradient u ((extChartAt model p).symm z)‖ / Real.sqrt
        (energy lam (u ((extChartAt model p).symm z))
          (gradient u ((extChartAt model p).symm z)))) •
      (ContinuousLinearMap.id ℝ Plane - endomorphismCoordinate p (gradientProjection u) z) := by
  rw [← coordinate_complement p u hz]
  ext w : 1
  simp only [endomorphismCoordinate, weightedComplementaryProjection,
    ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    smul_apply, map_smul]

omit [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private theorem ratio_bounds (u : M → ℝ) (lam : ℝ) (hlam : 0 < lam)
    (hreg : ZeroIsRegular u) (x : M) :
    0 ≤ ‖gradient u x‖ / Real.sqrt (energy lam (u x) (gradient u x)) ∧
    ‖gradient u x‖ / Real.sqrt (energy lam (u x) (gradient u x)) ≤ 1 := by
  have hE := energy_pos_on_surface hlam hreg x
  refine ⟨div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  rw [div_le_one (Real.sqrt_pos.mpr hE)]
  apply (Real.le_sqrt (norm_nonneg _) hE.le).2
  exact le_add_of_nonneg_right (mul_nonneg hlam.le (sq_nonneg _))

end AmbientMore

section ChartBounds
variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M]

private theorem chart_bounds (g : SmoothMetric M) (N : ℕ) (p : M) (χ : M → ℝ)
    (hχ : ContMDiff model 𝓘(ℝ, ℝ) ∞ χ)
    (hs : tsupport χ ⊆ (extChartAt model p).source)
    (Ω : TopologicalSpace.Opens Plane) (hcompact : IsCompact (closure (Ω : Set Plane)))
    (htarget : closure (Ω : Set Plane) ⊆ (extChartAt model p).target)
    (hplateau : ∀ z ∈ Ω, χ ((extChartAt model p).symm z) = 1) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ B : ℝ, 0 < B ∧
      (∀ᵐ z ∂volume.restrict (Ω : Set Plane), ∀ C ∈ chartProjectionFiber g p z,
        ‖ContinuousLinearMap.id ℝ Plane - C‖ ≤ B) ∧
      ∀ (u : M → ℝ) (lam : ℝ), IsEigenfunction u lam → 0 < lam →
        IsMorse u → ZeroIsRegular u → (criticalSet u).encard ≤ N →
        (∫ x, Real.log (energy lam (u x) (gradient u x)) ∂riemannianVolume g) = 0 →
      let P := fun z ↦ ContinuousLinearMap.id ℝ Plane -
        endomorphismCoordinate p (gradientProjection u) z
      let W := endomorphismCoordinate p (weightedComplementaryProjection u lam)
      let D := fun z ↦ (trivializationAt Plane (TangentSpace model : M → Type _) p).continuousLinearMapAt ℝ ((extChartAt model p).symm z)
        (endomorphismDivergence (weightedComplementaryProjection u lam) ((extChartAt model p).symm z))
      MemLp P 3 (volume.restrict (Ω : Set Plane)) ∧
      (∀ᵐ z ∂volume.restrict (Ω : Set Plane), ‖P z‖ ≤ B) ∧
      AEStronglyMeasurable W (volume.restrict (Ω : Set Plane)) ∧
      (∀ᵐ z ∂volume.restrict (Ω : Set Plane), ‖W z‖ ≤ B) ∧
      MemLp D (3 / 2) (volume.restrict (Ω : Set Plane)) ∧
      eLpNorm D (3 / 2) (volume.restrict (Ω : Set Plane)) ≤ ENNReal.ofReal B ∧
      CanonicalWeakDivergenceTests g p Ω W D := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hΩ : (Ω : Set Plane) ⊆ (extChartAt model p).target := subset_closure.trans htarget
  let μ := volume.restrict (Ω : Set Plane)
  let : IsFiniteMeasure μ := ⟨by
    change volume.restrict (Ω : Set Plane) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact (measure_mono subset_closure).trans_lt hcompact.measure_lt_top⟩
  let : MeasurableSpace (Plane →L[ℝ] Plane) := borel _
  let : BorelSpace (Plane →L[ℝ] Plane) := ⟨rfl⟩
  obtain ⟨A, F, hA, hF, hframe⟩ := exists_chart_frame_opNorm_bounds g p _ hcompact htarget
  obtain ⟨L, hL, hlocal, _⟩ := exists_surface_cutoff_localization_lp_bounds g p χ hχ hs
    (3 / 2) (by rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]; norm_num)
      (ENNReal.div_ne_top (by norm_num) (by norm_num))
  obtain ⟨K, hK, hglobal⟩ :=
    exists_uniform_weakDivergence_weightedComplementaryProjection_lp_bounds g N
      (3 / 2) (by norm_num) (by norm_num)
  have hq : ENNReal.ofReal (3 / 2 : ℝ) = (3 / 2 : ℝ≥0∞) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  let B : ℝ := 1 + F * A + F * L * K
  have hB : 0 < B := by dsimp only [B]; positivity
  have hproj : 1 + F * A ≤ B := le_add_of_nonneg_right (mul_nonneg (mul_nonneg hF hL.le) hK.le)
  have hdiv : F * L * K ≤ B := le_add_of_nonneg_left (by positivity)
  have hfiber : ∀ᵐ z ∂μ, ∀ C ∈ chartProjectionFiber g p z,
      ‖ContinuousLinearMap.id ℝ Plane - C‖ ≤ 1 + F * A := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with z hz C hC
    calc
      _ ≤ ‖ContinuousLinearMap.id ℝ Plane‖ + ‖C‖ := norm_sub_le _ _
      _ ≤ 1 + F * A := by
        rw [ContinuousLinearMap.norm_id]
        gcongr
        exact ((chartProjectionFiber_closed_and_gradientProjection_mem g p (hΩ hz)).2.1 _ hC).trans
          (mul_le_mul (hframe z (subset_closure hz)).2 (hframe z (subset_closure hz)).1
            (ContinuousLinearMap.opNorm_nonneg _) hF)
  refine ⟨B, hB, hfiber.mono (fun _ hz C hC ↦ (hz C hC).trans hproj), ?_⟩
  intro u lam hu hlam hm hreg hN hmean
  let P := fun z ↦ ContinuousLinearMap.id ℝ Plane -
    endomorphismCoordinate p (gradientProjection u) z
  let W := endomorphismCoordinate p (weightedComplementaryProjection u lam)
  let D₀ := endomorphismDivergence (weightedComplementaryProjection u lam)
  let D := fun z ↦ (trivializationAt Plane (TangentSpace model : M → Type _) p).continuousLinearMapAt ℝ ((extChartAt model p).symm z) (D₀ ((extChartAt model p).symm z))
  have hS : (criticalSet u).Finite := finite_of_encard_le_coe hN
  have hQm : AEStronglyMeasurable (endomorphismCoordinate p (gradientProjection u)) μ :=
    coordinate_aestronglyMeasurable_off_finite p (criticalSet u) hS Ω hΩ _
      (fun z hz hn ↦ coordinate_continuousAt p _ hz (gradientProjection_contMDiffAt u hu.1 hn))
  have hPm : AEStronglyMeasurable P μ := aestronglyMeasurable_const.sub hQm
  have hWm : AEStronglyMeasurable W μ :=
    coordinate_aestronglyMeasurable_off_finite p (criticalSet u) hS Ω hΩ _
      (fun z hz hn ↦ coordinate_continuousAt p _ hz
        (weightedComplementaryProjection_smooth u lam hu.1 hn (energy_pos_on_surface hlam hreg _)))
  have hDm : AEStronglyMeasurable D μ :=
    coordinate_aestronglyMeasurable_off_finite p (criticalSet u) hS Ω hΩ _
      (fun z hz hn ↦ vector_coordinate_continuousAt p _ hz
        (divergence_weighted_smooth u lam hu hlam hreg hn))
  have hPbound : ∀ᵐ z ∂μ, ‖P z‖ ≤ 1 + F * A := by
    filter_upwards [hfiber, ae_noncritical g p u _ Ω.isOpen.measurableSet hΩ hS,
      ae_restrict_mem Ω.isOpen.measurableSet] with z hf hn hz
    exact hf _ ((chartProjectionFiber_closed_and_gradientProjection_mem g p (hΩ hz)).2.2 _ hn)
  have hWbound : ∀ᵐ z ∂μ, ‖W z‖ ≤ 1 + F * A := by
    filter_upwards [hPbound, ae_restrict_mem Ω.isOpen.measurableSet] with z hp hz
    dsimp only [W]
    rw [coordinate_weighted p u lam (hΩ hz), norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (ratio_bounds u lam hlam hreg _).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ratio_bounds u lam hlam hreg _).2).trans hp
  obtain ⟨hDlp, hDnorm, _, hweak⟩ := hglobal u lam hu hlam hm hreg hN hmean
  rw [hq] at hDlp hDnorm
  have hDmeas : Measurable (fun x ↦ ‖D₀ x‖) := by
    apply ContinuousOn.measurable_of_countable_compl (s := (criticalSet u)ᶜ) _
      (by simpa only [compl_compl] using hS.countable)
    intro x hx
    exact (norm_section_continuousAt _ (divergence_weighted_smooth u lam hu hlam hreg hx)).continuousWithinAt
  have hDbound : eLpNorm (fun x ↦ ‖D₀ x‖) (3 / 2) (riemannianVolume g) ≤ ENNReal.ofReal K := by
    rw [← ENNReal.ofReal_toReal hDlp.ne]
    exact ENNReal.ofReal_le_ofReal (by simpa only [toReal_eLpNorm] using hDnorm)
  let d := chartScalarLocalization p (fun x ↦ χ x * ‖D₀ x‖)
  have hdm : Measurable d := (hlocal (fun x ↦ ‖D₀ x‖) hDmeas).1
  have hdnorm : eLpNorm d (3 / 2) μ ≤ ENNReal.ofReal L * ENNReal.ofReal K := by
    calc
      _ ≤ eLpNorm d (3 / 2) volume := eLpNorm_mono_measure _ Measure.restrict_le_self
      _ ≤ ENNReal.ofReal L * eLpNorm (fun x ↦ ‖D₀ x‖) (3 / 2) (riemannianVolume g) :=
        (hlocal (fun x ↦ ‖D₀ x‖) hDmeas).2
      _ ≤ _ := mul_le_mul_right hDbound _
  have hDmajor : ∀ᵐ z ∂μ, ‖D z‖ ≤ F * ‖d z‖ := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with z hz
    dsimp only [d]
    rw [scalar_on_target p _ (hΩ hz), hplateau z hz, one_mul, norm_norm]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hframe z (subset_closure hz)).2 (norm_nonneg _))
  have hDb : eLpNorm D (3 / 2) μ ≤ ENNReal.ofReal (F * L * K) := by
    calc
      _ ≤ ENNReal.ofReal F * eLpNorm d (3 / 2) μ :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul hDm hDmajor _
      _ ≤ ENNReal.ofReal F * (ENNReal.ofReal L * ENNReal.ofReal K) :=
        mul_le_mul_right hdnorm _
      _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul hF, ← ENNReal.ofReal_mul (mul_nonneg hF hL.le)]
  have hDmem : MemLp D (3 / 2) μ := hDb.trans_lt ENNReal.ofReal_lt_top
  have hWlp : MemLp W 3 μ := MemLp.of_bound hWm _ hWbound
  refine ⟨MemLp.of_bound hPm _ hPbound,
    hPbound.mono (fun _ hz ↦ hz.trans hproj), hWm,
    hWbound.mono (fun _ hz ↦ hz.trans hproj), hDmem,
    hDb.trans (ENNReal.ofReal_le_ofReal hdiv), ?_⟩
  exact chart_weak_divergence_of_surface_weak_divergence g p hΩ
    (weightedComplementaryProjection u lam) D₀
    (show IntegrableOn W (Ω : Set Plane) volume from hWlp.integrable (by norm_num)).locallyIntegrableOn (fun X hX _ ↦ hweak X hX)

end ChartBounds

section LocalLimits
variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

private theorem scalar_data (g : SmoothMetric M) (p : M) (χ : M → ℝ)
    (hχ : ContMDiff model 𝓘(ℝ, ℝ) ∞ χ) (hs : tsupport χ ⊆ (extChartAt model p).source)
    (vseq : ℕ → M → ℝ) (v : M → ℝ) (hv : Measurable v)
    (hvlp : MemLp v 3 (riemannianVolume g))
    (hseq : ∀ n, ContMDiff model 𝓘(ℝ, ℝ) ∞ (vseq n))
    (hlim : Tendsto (fun n ↦ eLpNorm (vseq n - v) 3 (riemannianVolume g)) atTop (𝓝 0))
    (Ω : TopologicalSpace.Opens Plane) :
    let μ := volume.restrict (Ω : Set Plane)
    let V := chartScalarLocalization p (fun x ↦ χ x * v x)
    let Vseq := fun n ↦ chartScalarLocalization p (fun x ↦ χ x * vseq n x)
    MemLp V 3 μ ∧ (∀ n, MemLp (Vseq n) 3 μ) ∧
      Tendsto (fun n ↦ eLpNorm (Vseq n - V) 3 μ) atTop (𝓝 0) := by
  obtain ⟨L, _, hlocal, _⟩ := exists_surface_cutoff_localization_lp_bounds g p χ hχ hs
    3 (by norm_num) (by norm_num)
  have hlp (f : M → ℝ) (hf : Measurable f) (hfLp : MemLp f 3 (riemannianVolume g)) :
      MemLp (chartScalarLocalization p (fun x ↦ χ x * f x)) 3 volume :=
    (hlocal f hf).2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfLp.eLpNorm_lt_top)
  refine ⟨(hlp v hv hvlp).restrict _, fun n ↦ ?_, ?_⟩
  · exact (hlp (vseq n) (hseq n).continuous.measurable
      ((hseq n).continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).restrict _
  · apply tendsto_restrict
    have hmajor := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal L) hlim
      (Or.inr ENNReal.ofReal_ne_top)
    simp only [mul_zero] at hmajor
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmajor
      (fun _ ↦ bot_le)
    intro n
    dsimp only
    rw [← scalar_sub]
    have heq : (fun x ↦ χ x * vseq n x) - (fun x ↦ χ x * v x) =
        fun x ↦ χ x * (vseq n x - v x) := by
      funext x
      exact (mul_sub _ _ _).symm
    rw [heq]
    exact (hlocal (vseq n - v) ((hseq n).continuous.measurable.sub hv)).2

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem canonical_tests_congr (g : SmoothMetric M) (p : M) (Ω : TopologicalSpace.Opens Plane)
    {C C' : Plane → Plane →L[ℝ] Plane} {D D' : Plane → Plane}
    (hC : C =ᵐ[volume.restrict (Ω : Set Plane)] C')
    (hD : D =ᵐ[volume.restrict (Ω : Set Plane)] D')
    (h : CanonicalWeakDivergenceTests g p Ω C D) :
    CanonicalWeakDivergenceTests g p Ω C' D' := by
  intro l ψ
  obtain ⟨h1, h2, h3, heq⟩ := h l ψ
  have hL : (fun z ↦ metricDensity g p z *
      (∑ k : Fin 2, metricComponent g p l k z * (D z) k) * ψ z) =ᵐ[
        volume.restrict (Ω : Set Plane)]
      (fun z ↦ metricDensity g p z *
        (∑ k : Fin 2, metricComponent g p l k z * (D' z) k) * ψ z) := by
    filter_upwards [hD] with z hz
    rw [hz]
  have hR : (fun z ↦ metricDensity g p z * ∑ i : Fin 2,
      (C z (EuclideanSpace.single l 1)) i *
        fderiv ℝ (ψ : Plane → ℝ) z (EuclideanSpace.single i 1)) =ᵐ[
        volume.restrict (Ω : Set Plane)]
      (fun z ↦ metricDensity g p z * ∑ i : Fin 2,
        (C' z (EuclideanSpace.single l 1)) i *
          fderiv ℝ (ψ : Plane → ℝ) z (EuclideanSpace.single i 1)) := by
    filter_upwards [hC] with z hz
    rw [hz]
  have hT : (fun z ↦ metricDensity g p z *
      (∑ i : Fin 2, (C z (endomorphismConnectionCoordinate g p z
        (EuclideanSpace.single i 1) (EuclideanSpace.single l 1))) i) * ψ z) =ᵐ[
        volume.restrict (Ω : Set Plane)]
      (fun z ↦ metricDensity g p z *
        (∑ i : Fin 2, (C' z (endomorphismConnectionCoordinate g p z
          (EuclideanSpace.single i 1) (EuclideanSpace.single l 1))) i) * ψ z) := by
    filter_upwards [hC] with z hz
    rw [hz]
  exact ⟨h1.congr hL, h2.congr hR, h3.congr hT,
    (integral_congr_ae hL).symm.trans
      (heq.trans (by rw [integral_congr_ae hR, integral_congr_ae hT]))⟩

variable [ConnectedSpace M]

private theorem product_chart_tests (g : SmoothMetric M)
    (N : ℕ) (p : M) (χ : M → ℝ) (Ω : TopologicalSpace.Opens Plane)
    (hΩ : (Ω : Set Plane) ⊆ (extChartAt model p).target)
    (hplateau : ∀ z ∈ Ω, χ ((extChartAt model p).symm z) = 1) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∀ (u : M → ℝ) (lam : ℝ), IsEigenfunction u lam → 0 < lam →
      IsMorse u → ZeroIsRegular u → (criticalSet u).encard ≤ N →
      (∫ x, Real.log (energy lam (u x) (gradient u x)) ∂riemannianVolume g) = 0 →
    let v := fun x ↦ Real.log (energy lam (u x) (gradient u x))
    let V := chartScalarLocalization p (fun x ↦ χ x * v x)
    let W := endomorphismCoordinate p (weightedComplementaryProjection u lam)
    let P := fun z ↦ ContinuousLinearMap.id ℝ Plane - endomorphismCoordinate p (gradientProjection u) z
    let D := fun z ↦ (trivializationAt Plane (TangentSpace model : M → Type _) p).continuousLinearMapAt ℝ
      ((extChartAt model p).symm z) (endomorphismDivergence (weightedComplementaryProjection u lam)
        ((extChartAt model p).symm z))
    LocallyIntegrableOn W (Ω : Set Plane) volume →
    CanonicalWeakDivergenceTests g p Ω (fun z ↦ V z • W z)
      (fun z ↦ V z • D z - (2 : ℝ) • P z (D z)) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro u lam hu hlam hm hreg hN hmean v V W P D hW
  let W₀ := weightedComplementaryProjection u lam
  let D₀ := endomorphismDivergence W₀
  let R₀ := fun x ↦ ContinuousLinearMap.id ℝ (TangentSpace model x) - gradientProjection u x
  let U₀ := fun x ↦ v x • W₀ x
  let F₀ := fun x ↦ v x • D₀ x - (2 : ℝ) • R₀ x (D₀ x)
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  let e := extChartAt model p
  have hv : ContMDiff model 𝓘(ℝ, ℝ) ∞ v := log_energy_contMDiff u hu.1 hlam hreg
  have hvchart : ContinuousOn (fun z ↦ v (e.symm z)) (Ω : Set Plane) :=
    hv.continuous.comp_continuousOn ((continuousOn_extChartAt_symm (I := model) p).mono hΩ)
  have hUeq (z : Plane) : endomorphismCoordinate p U₀ z = v (e.symm z) • W z := by
    ext w : 1
    simp only [U₀, W, W₀, e, endomorphismCoordinate, ContinuousLinearMap.inCoordinates,
      ContinuousLinearMap.comp_apply, smul_apply, map_smul]
  have hU : LocallyIntegrableOn (endomorphismCoordinate p U₀) (Ω : Set Plane) volume := by
    have heq : endomorphismCoordinate p U₀ = fun z ↦ v (e.symm z) • W z := funext hUeq
    rw [heq]
    exact hW.continuousOn_smul Ω.isOpen.isLocallyClosed hvchart
  have htests := chart_weak_divergence_of_surface_weak_divergence g p hΩ U₀ F₀ hU
    (fun X hX _ ↦ weakDivergence_logEnergy_weightedComplementaryProjection g N u lam hu hlam hm hreg hN hmean X hX)
  have hVe (z : Plane) (hz : z ∈ Ω) : V z = v (e.symm z) := by
    change chartScalarLocalization p (fun x ↦ χ x * v x) z = _
    rw [scalar_on_target p _ (hΩ hz), hplateau z hz, one_mul]
  apply canonical_tests_congr g p Ω _ _ htests
  · filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with z hz
    rw [hUeq, hVe z hz]
  · filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with z hz
    have hx : e.symm z ∈ τ.baseSet := by
      simpa only [τ, e, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
        e.map_target (hΩ hz)
    have hconj : τ.continuousLinearMapAt ℝ (e.symm z) (R₀ (e.symm z) (D₀ (e.symm z))) =
        P z (D z) := by
      change _ = (ContinuousLinearMap.id ℝ Plane -
        endomorphismCoordinate p (gradientProjection u) z) (D z)
      rw [← coordinate_complement p u (hΩ hz)]
      change τ.continuousLinearMapAt ℝ _ (R₀ _ (D₀ _)) =
        τ.continuousLinearMapAt ℝ _ (R₀ _ (τ.symmL ℝ _ (τ.continuousLinearMapAt ℝ _ (D₀ _))))
      rw [τ.symmL_continuousLinearMapAt (R := ℝ) hx]
    change τ.continuousLinearMapAt ℝ (e.symm z) (F₀ (e.symm z)) = _
    simp only [F₀, map_sub, map_smul, hconj, hVe z hz]
    rfl

end LocalLimits

/-- The original weighted complementary projections and their original
Levi-Civita divergences supply all local data for the transverse limit passage. -/
theorem original_complementary_projection_chart_data
    [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M]
    (g : SmoothMetric M) :
  letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  ∀ (N : ℕ) (u : ℕ → M → ℝ) (lam : ℕ → ℝ),
    Tendsto lam atTop atTop →
    (∀ n, 1 ≤ lam n ∧ IsEigenfunction (u n) (lam n) ∧
      IsMorse (u n) ∧ ZeroIsRegular (u n) ∧ (criticalSet (u n)).encard ≤ N ∧
      (∫ x, Real.log (energy (lam n) (u n x) (gradient (u n) x))
        ∂riemannianVolume g) = 0) →
  ∀ (v : M → ℝ), Measurable v → MemLp v 3 (riemannianVolume g) →
    Tendsto (fun n ↦ eLpNorm
      ((fun x ↦ Real.log (energy (lam n) (u n x) (gradient (u n) x))) - v)
      3 (riemannianVolume g)) atTop (𝓝 0) →
  ∀ (p : M) (χ : M → ℝ), ContMDiff model 𝓘(ℝ, ℝ) ∞ χ →
    tsupport χ ⊆ (extChartAt model p).source →
  ∀ (Ω : TopologicalSpace.Opens Plane), IsCompact (closure (Ω : Set Plane)) →
    closure (Ω : Set Plane) ⊆ (extChartAt model p).target →
    (∀ z ∈ Ω, χ ((extChartAt model p).symm z) = 1) →
  ∀ (C : Plane → Plane →L[ℝ] Plane),
    AEStronglyMeasurable C (volume.restrict (Ω : Set Plane)) →
    Tendsto (fun n ↦ eLpNorm
      (endomorphismCoordinate p (gradientProjection (u n)) - C)
      3 (volume.restrict (Ω : Set Plane))) atTop (𝓝 0) →
    (∀ᵐ z ∂volume.restrict (Ω : Set Plane), C z ∈ chartProjectionFiber g p z) →
  let μ := volume.restrict (Ω : Set Plane)
  let V := chartScalarLocalization p (fun x ↦ χ x * v x)
  let Vseq := fun n ↦ chartScalarLocalization p (fun x ↦ χ x *
    Real.log (energy (lam n) (u n x) (gradient (u n) x)))
  let P := fun z ↦ ContinuousLinearMap.id ℝ Plane - C z
  let Pseq := fun n z ↦ ContinuousLinearMap.id ℝ Plane -
    endomorphismCoordinate p (gradientProjection (u n)) z
  let Wseq := fun n ↦ endomorphismCoordinate p (weightedComplementaryProjection (u n) (lam n))
  let Dseq := fun n z ↦
    (trivializationAt Plane (TangentSpace model : M → Type _) p).continuousLinearMapAt ℝ
      ((extChartAt model p).symm z)
      (endomorphismDivergence (weightedComplementaryProjection (u n) (lam n))
        ((extChartAt model p).symm z))
  ∃ B : ℝ, 0 < B ∧
    MemLp V 3 μ ∧ (∀ n, MemLp (Vseq n) 3 μ) ∧
    Tendsto (fun n ↦ eLpNorm (Vseq n - V) 3 μ) atTop (𝓝 0) ∧
    (∀ᵐ z ∂μ, ‖P z‖ ≤ B) ∧
    (∀ n, MemLp (Pseq n) 3 μ) ∧
    Tendsto (fun n ↦ eLpNorm (Pseq n - P) 3 μ) atTop (𝓝 0) ∧
    (∀ n, AEStronglyMeasurable (Wseq n) μ) ∧
    (∀ n, ∀ᵐ z ∂μ, ‖Wseq n z‖ ≤ B) ∧
    (∀ n, MemLp (Dseq n) (3 / 2) μ) ∧
    (∀ n, eLpNorm (Dseq n) (3 / 2) μ ≤ ENNReal.ofReal B) ∧
    (∀ (ell : (Plane →L[ℝ] Plane) →L[ℝ] ℝ) (φ : Plane → ℝ), Integrable φ μ →
      Tendsto (fun n ↦ ∫ z, ell (Wseq n z) * φ z ∂μ) atTop
        (𝓝 ((2 / Real.pi) * ∫ z, ell (P z) * φ z ∂μ))) ∧
    (∀ n, CanonicalWeakDivergenceTests g p Ω (Wseq n) (Dseq n)) ∧
    (∀ n, CanonicalWeakDivergenceTests g p Ω (fun z ↦ Vseq n z • Wseq n z)
      (fun z ↦ Vseq n z • Dseq n z - (2 : ℝ) • Pseq n z (Dseq n z))) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro N u lam hlamTop hdata v hv hvlp hlim p χ hχ hs Ω hcompact htarget hplateau C hCm hClim hCfiber μ V Vseq P Pseq Wseq Dseq
  have hΩ : (Ω : Set Plane) ⊆ (extChartAt model p).target := subset_closure.trans htarget
  let : IsFiniteMeasure μ := ⟨by
    change volume.restrict (Ω : Set Plane) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact (measure_mono subset_closure).trans_lt hcompact.measure_lt_top⟩
  have hlam (n : ℕ) : 0 < lam n := lt_of_lt_of_le zero_lt_one (hdata n).1
  have hu (n : ℕ) : IsEigenfunction (u n) (lam n) := (hdata n).2.1
  have hm (n : ℕ) : IsMorse (u n) := (hdata n).2.2.1
  have hreg (n : ℕ) : ZeroIsRegular (u n) := (hdata n).2.2.2.1
  have hN (n : ℕ) : (criticalSet (u n)).encard ≤ N := (hdata n).2.2.2.2.1
  have hmean (n : ℕ) : (∫ x, Real.log (energy (lam n) (u n x) (gradient (u n) x))
      ∂riemannianVolume g) = 0 := (hdata n).2.2.2.2.2
  obtain ⟨B, hB, hBfiber, hbounds⟩ := chart_bounds g N p χ hχ hs Ω hcompact htarget hplateau
  have hn (n : ℕ) := hbounds (u n) (lam n) (hu n) (hlam n) (hm n) (hreg n) (hN n) (hmean n)
  have hPm : AEStronglyMeasurable P μ := aestronglyMeasurable_const.sub hCm
  have hPb : ∀ᵐ z ∂μ, ‖P z‖ ≤ B := by
    filter_upwards [hBfiber, hCfiber] with z hb hc
    exact hb _ hc
  have hPlim : Tendsto (fun n ↦ eLpNorm (Pseq n - P) 3 μ) atTop (𝓝 0) := by
    have heq (n : ℕ) : Pseq n - P = -(endomorphismCoordinate p (gradientProjection (u n)) - C) := by
      funext z
      dsimp only [Pseq, P, Pi.sub_apply, Pi.neg_apply]
      abel
    simpa only [heq, eLpNorm_neg] using hClim
  have hV := scalar_data g p χ hχ hs
    (fun n x ↦ Real.log (energy (lam n) (u n x) (gradient (u n) x))) v hv hvlp
    (fun n ↦ log_energy_contMDiff (u n) (hu n).1 (hlam n) (hreg n)) hlim Ω
  have hWm (n : ℕ) : AEStronglyMeasurable (Wseq n) μ := (hn n).2.2.1
  have hWb (n : ℕ) : ∀ᵐ z ∂μ, ‖Wseq n z‖ ≤ B := (hn n).2.2.2.1
  refine ⟨B, hB, hV.1, hV.2.1, hV.2.2, hPb, fun n ↦ (hn n).1,
    hPlim, hWm, hWb, fun n ↦ (hn n).2.2.2.2.1,
    fun n ↦ (hn n).2.2.2.2.2.1, ?_, fun n ↦ (hn n).2.2.2.2.2.2, ?_⟩
  · let f : ℕ → M → ℝ := fun n x ↦ ‖gradient (u n) x‖ /
      Real.sqrt (energy (lam n) (u n x) (gradient (u n) x))
    have hfc (n : ℕ) : Continuous (f n) := by
      have hr : Continuous (fun x ↦ ‖gradient (u n) x‖) := continuous_iff_continuousAt.2
        (fun x ↦ norm_section_continuousAt _ (gradient_contMDiff (u n) (hu n).1 x))
      exact hr.div (energy_contMDiff (u n) (hu n).1 (lam n)).continuous.sqrt
        (fun x ↦ (Real.sqrt_pos.mpr (energy_pos_on_surface (hlam n) (hreg n) x)).ne')
    have hfb (n : ℕ) (x : M) : |f n x| ≤ 1 := by
      rw [abs_of_nonneg (ratio_bounds (u n) (lam n) (hlam n) (hreg n) x).1]
      exact (ratio_bounds (u n) (lam n) (hlam n) (hreg n) x).2
    have hflim := tendsto_integral_gradient_div_sqrt_energy g N u lam hu hlam hm hreg hN hmean hlamTop
    intro ell φ hφ
    have h := tendsto_integral_chart_bounded_product_of_weakStar g p Ω hcompact htarget f (2 / Real.pi) 1 (by norm_num) hfc hfb
      hflim Pseq P B hB.le (fun n ↦ (hn n).1.aestronglyMeasurable) hPm
      (fun n ↦ (hn n).2.1) hPb hPlim ell φ hφ
    apply h.congr
    intro n
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with z hz
    rw [show Wseq n z = f n ((extChartAt model p).symm z) • Pseq n z from
      coordinate_weighted p (u n) (lam n) (hΩ hz)]
  · intro n
    exact product_chart_tests g N p χ Ω hΩ hplateau (u n) (lam n)
      (hu n) (hlam n) (hm n) (hreg n) (hN n) (hmean n)
      (show IntegrableOn (Wseq n) (Ω : Set Plane) volume from
        (MemLp.of_bound (p := (3 : ℝ≥0∞)) (hWm n) B (hWb n)).integrable (by norm_num)).locallyIntegrableOn

end CriticalPoint
