module

public import CriticalPoint.Asymptotics.IntrinsicProjectionLpConvergence
public import CriticalPoint.Spectral.TracefreeMassRealization
import CriticalPoint.Geometry.ChartScalarExtension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Global realization of compatible chart projection limits

On a compact Hausdorff smooth Borel surface with its original smooth metric,
let the smooth functions u_n have finite critical sets, let v be measurable,
and let a be a native tracefree mass. Suppose that on every relatively compact
cutoff-one chart, the actual gradient-projection coordinates converge in L3 to
(1 + V²)A + I/2, where V is the cutoff localization of v and A is the completed
cutoff chart of a. Assume these limits belong almost everywhere to the actual
metric projection fibers.

`exists_global_projection_limit_of_chart_limits` constructs one actual mass
representative T and the literal tensor Q = (1 + v²)T + I/2. It proves chart
measurability, almost-everywhere intrinsic self-adjointness, idempotence and
trace one, and convergence of the entire given sequence to Q in every finite
intrinsic Lq for real q ≥ 1. The same Q agrees with the prescribed expression
on every cutoff-one patch. Norms and integration use `tracefreeFieldMassNorm g`
and `riemannianVolume g` with exactly the metric instance induced by g.

The mass realization theorem supplies T and coherence in every cutoff chart.
Linearity of tangent conjugation gives the formula and chart measurability
of Q. Centered smooth cutoff plateaus cover the surface. Conjugation transfers
the metric projection-fiber identities to the tangent spaces, and the genuine
metric chart volume transports their exceptional null sets. A finite subcover
gives the global identities. Chart coherence then identifies the local L3
limits with Q, so `gradientProjection_tendsto_intrinsic_Lp_of_chart_L3` supplies
all finite intrinsic Lq convergence without selecting a further subsequence.

This is the global realization step of Gu--Yau, `critical-points.pdf`,
Proposition 4.3, pp. 13–14, equations (4.1)–(4.2). The original-sequence
assembly supplies the chart limits; no eigenfunction or extra regularity
hypothesis is needed for this step.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Bundle Filter Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
noncomputable section
namespace CriticalPoint

attribute [local instance] finiteAtlasEndNormed finiteAtlasEndSpace
  finiteAtlasDerivativeEndNormed finiteAtlasDerivativeEndSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M]

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem realization_coordinate_formula (p : M) (v : M → ℝ)
    (T : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    {z : Plane} (hz : z ∈ (extChartAt model p).target) :
    endomorphismCoordinate p (fun x ↦ (1 + v x ^ 2) • T x +
      (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (TangentSpace model x)) z =
      (1 + v ((extChartAt model p).symm z) ^ 2) • endomorphismCoordinate p T z +
        (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ Plane := by
  have hx : (extChartAt model p).symm z ∈
      (trivializationAt Plane (TangentSpace model : M → Type _) p).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt model p).map_target hz
  apply ContinuousLinearMap.ext
  intro w
  simp only [endomorphismCoordinate_apply, add_apply, smul_apply, map_add, map_smul,
    ContinuousLinearMap.id_apply, Trivialization.continuousLinearMapAt_symmL _ hx]

omit [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem realization_chart_measurable (v : M → ℝ) (hv : Measurable v)
    (T : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (hT : SectionChartMeasurable (F := Plane →L[ℝ] Plane) T) :
    SectionChartMeasurable (F := Plane →L[ℝ] Plane)
      (fun x ↦ (1 + v x ^ 2) • T x +
        (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (TangentSpace model x)) := by
  intro p
  let e := trivializationAt (Plane →L[ℝ] Plane)
    (fun x : M ↦ TangentSpace model x →L[ℝ] TangentSpace model x) p
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  have hcoeff : Measurable (fun x : e.baseSet ↦ 1 + v x.1 ^ 2) :=
    measurable_const.add ((hv.comp measurable_subtype_coe).pow_const 2)
  convert (hcoeff.smul (hT p)).add
    (measurable_const (a := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ Plane)) using 1
  funext x
  rw [(e.linear ℝ x.2).map_add, (e.linear ℝ x.2).map_smul,
    (e.linear ℝ x.2).map_smul]
  congr 2
  apply ContinuousLinearMap.ext
  intro w
  change τ.continuousLinearMapAt ℝ x.1 (τ.symmL ℝ x.1 w) = w
  exact τ.continuousLinearMapAt_symmL x.2.1 w

private theorem realization_chart_coherence (g : SmoothMetric M) (v : M → ℝ)
    (a : TracefreeCompletion g .mass)
    (T : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (hT : TracefreeCorrectionLpReview.MassRepresentative g a T)
    (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (Ω : TopologicalSpace.Opens Plane)
    (ht : (Ω : Set Plane) ⊆ (extChartAt model p).target)
    (hone : ∀ z ∈ Ω, χ ((extChartAt model p).symm z) = 1) :
    ∀ᵐ z ∂volume.restrict (Ω : Set Plane),
      endomorphismCoordinate p (fun x ↦ (1 + v x ^ 2) • T x +
        (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (TangentSpace model x)) z =
      (1 + (chartScalarLocalization p (fun x ↦ χ x * v x) z) ^ 2) •
        (tracefreeMassChart g p χ hs a z) +
          (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ Plane := by
  filter_upwards [ae_restrict_of_ae (hT.2.2.2.2.2 p χ hs),
    ae_restrict_mem Ω.isOpen.measurableSet] with z hz hzΩ
  have hzt := ht hzΩ
  rw [ite_eq_left hzt, hone z hzΩ, one_smul] at hz
  rw [realization_coordinate_formula p v T hzt, hz]
  have hV : chartScalarLocalization p (fun x ↦ χ x * v x) z =
      v ((extChartAt model p).symm z) := by
    change Function.extend Subtype.val
      (fun y : (extChartAt model p).target ↦ χ ((extChartAt model p).symm y) *
        v ((extChartAt model p).symm y)) 0 (Subtype.val ⟨z, hzt⟩) = _
    rw [Function.Injective.extend_apply Subtype.val_injective]
    rw [hone z hzΩ, one_mul]
  rw [hV]

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem realization_fiber_intrinsic (g : SmoothMetric M) (p : M)
    (Q : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    {z : Plane} (hz : z ∈ (extChartAt model p).target)
    (hQ : endomorphismCoordinate p Q z ∈ chartProjectionFiber g p z) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    let x := (extChartAt model p).symm z
    (Q x).adjoint = Q x ∧ (Q x).comp (Q x) = Q x ∧
      LinearMap.trace ℝ (TangentSpace model x) (Q x).toLinearMap = 1 := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let x := (extChartAt model p).symm z
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  have hx : x ∈ τ.baseSet := by
    simpa only [x, τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt model p).map_target hz
  let e := τ.continuousLinearEquivAt ℝ x hx
  have hf : e.toContinuousLinearMap = τ.continuousLinearMapAt ℝ x :=
    τ.coe_continuousLinearEquivAt_eq' hx
  have hi : e.symm.toContinuousLinearMap = τ.symmL ℝ x :=
    τ.symm_continuousLinearEquivAt_eq' hx
  let C := endomorphismCoordinate p Q z
  have hC : C = e.toContinuousLinearMap.comp ((Q x).comp e.symm.toContinuousLinearMap) := by
    rw [hf, hi]
    rfl
  have he (w : TangentSpace model x) : e.symm (C (e w)) = Q x w := by
    simp only [hC, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      e.symm_apply_apply]
  have hsym (v w : TangentSpace model x) : inner ℝ (Q x v) w = inner ℝ v (Q x w) := by
    have h := hQ.2.2 (e v) (e w)
    change inner ℝ (τ.symmL ℝ x (C (e v))) (τ.symmL ℝ x (e w)) =
      inner ℝ (τ.symmL ℝ x (e v)) (τ.symmL ℝ x (C (e w))) at h
    rw [← hi] at h
    simpa only [ContinuousLinearEquiv.coe_coe, he, e.symm_apply_apply] using h
  refine ⟨((ContinuousLinearMap.eq_adjoint_iff (Q x) (Q x)).2 hsym).symm, ?_, ?_⟩
  · apply ContinuousLinearMap.ext
    intro w
    have h := congrArg (fun A : Plane →L[ℝ] Plane ↦ e.symm (A (e w))) hQ.1
    change e.symm (C (C (e w))) = e.symm (C (e w)) at h
    simpa only [hC, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      e.symm_apply_apply] using h
  · have htrace : LinearMap.trace ℝ Plane C.toLinearMap =
        LinearMap.trace ℝ (TangentSpace model x) (Q x).toLinearMap := by
      rw [hC]
      change LinearMap.trace ℝ Plane (e.toLinearEquiv.conj (Q x).toLinearMap) = _
      exact LinearMap.trace_conj' (Q x).toLinearMap e.toLinearEquiv
    exact htrace.symm.trans hQ.2.1

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
private theorem exists_realization_plateau (p : M) :
    ∃ (χ : C^∞⟮model, M; ℝ⟯) (Ω : TopologicalSpace.Opens Plane),
      tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source ∧
      extChartAt model p p ∈ Ω ∧ IsCompact (closure (Ω : Set Plane)) ∧
      closure (Ω : Set Plane) ⊆ (extChartAt model p).target ∧
      ∀ z ∈ Ω, χ ((extChartAt model p).symm z) = 1 := by
  let e := extChartAt model p
  obtain ⟨R, hR, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((isOpen_extChartAt_target (I := model) p).mem_nhds (mem_extChartAt_target p))
  let η : ContDiffBump (e p) := ⟨R / 2, 3 * R / 4, by positivity, by linarith⟩
  have hηs : tsupport (η : Plane → ℝ) ⊆ e.target := by
    rw [η.tsupport_eq]
    exact (Metric.closedBall_subset_closedBall (by dsimp [η]; linarith)).trans hball
  obtain ⟨hχ, _, hs⟩ := contMDiff_hasCompactSupport_chartScalarExtension p η
    η.contDiff η.hasCompactSupport hηs
  let χ : C^∞⟮model, M; ℝ⟯ := ⟨chartScalarExtension p η, hχ⟩
  let Ω : TopologicalSpace.Opens Plane :=
    ⟨Metric.ball (e p) (R / 2), Metric.isOpen_ball⟩
  have hclosed : closure (Ω : Set Plane) = Metric.closedBall (e p) (R / 2) :=
    closure_ball _ (ne_of_gt (half_pos hR))
  have htarget : closure (Ω : Set Plane) ⊆ e.target := by
    rw [hclosed]
    exact (Metric.closedBall_subset_closedBall (by linarith)).trans hball
  refine ⟨χ, Ω, hs, Metric.mem_ball_self (half_pos hR), ?_, htarget, ?_⟩
  · rw [hclosed]
    exact isCompact_closedBall _ _
  · intro z hz
    have hzt : z ∈ e.target := htarget (subset_closure hz)
    change e.source.indicator (η ∘ e) (e.symm z) = 1
    rw [indicator_of_mem (e.map_target hzt)]
    simp only [Function.comp_apply, e.right_inv hzt]
    exact η.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)

private theorem realization_ae_patch (g : SmoothMetric M) (p : M)
    (Ω : TopologicalSpace.Opens Plane) (P : M → Prop)
    (hP : ∀ᵐ z ∂volume.restrict (Ω : Set Plane), P ((extChartAt model p).symm z)) :
    ∀ᵐ x ∂riemannianVolume g,
      x ∈ (extChartAt model p).source ∩ (extChartAt model p) ⁻¹' (Ω : Set Plane) → P x := by
  let e : PartialHomeomorph M Plane :=
    { toPartialEquiv := extChartAt model p
      continuousOn_toFun := continuousOn_extChartAt p
      continuousOn_invFun := continuousOn_extChartAt_symm p }
  have hs : IsOpen e.source := by
    simpa only [e, extChartAt_source] using (chartAt Plane p).open_source
  have ht : MeasurableSet e.target := (isOpen_extChartAt_target (I := model) p).measurableSet
  have hi : MeasurableEmbedding (fun z : e.target ↦ e.symm z) :=
    (hs.isOpenEmbedding_subtypeVal.comp
      e.toHomeomorphSourceTarget.symm.isOpenEmbedding).measurableEmbedding
  have hlocal : ∀ᵐ z ∂(volume : Measure Plane).restrict e.target,
      z ∈ Ω → P (e.symm z) := ae_restrict_of_ae ((ae_restrict_iff' Ω.isOpen.measurableSet).1 hP)
  have hw := (withDensity_absolutelyContinuous ((volume : Measure Plane).restrict e.target)
    (fun z ↦ ENNReal.ofReal (metricDensity g p z))).ae_le hlocal
  have hsub := (ae_restrict_iff_subtype ht).1 (ae_restrict_of_ae hw)
  have hm : ∀ᵐ x ∂metricChartVolume g p, e x ∈ Ω → P x := by
    change ∀ᵐ x ∂Measure.map (fun z : e.target ↦ e.symm z)
      ((((volume : Measure Plane).restrict e.target).withDensity
        (fun z ↦ ENNReal.ofReal (metricDensity g p z))).comap Subtype.val), _
    apply hi.ae_map_iff.2
    filter_upwards [hsub] with z hz hΩ
    exact hz (by simpa only [e.right_inv z.2] using hΩ)
  have hvol : (riemannianVolume g).restrict e.source = metricChartVolume g p :=
    (Classical.choose_spec (existsUnique_riemannianVolume g).exists) p
  rw [← hvol] at hm
  filter_upwards [(ae_restrict_iff' hs.measurableSet).1 hm] with x hx hxS
  exact hx hxS.1 hxS.2

private theorem realization_intrinsic_ae (g : SmoothMetric M)
    (Q : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (hlocal : ∀ p : M, ∃ Ω : TopologicalSpace.Opens Plane,
      extChartAt model p p ∈ Ω ∧ (Ω : Set Plane) ⊆ (extChartAt model p).target ∧
      ∀ᵐ z ∂volume.restrict (Ω : Set Plane),
        endomorphismCoordinate p Q z ∈ chartProjectionFiber g p z) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∀ᵐ x ∂riemannianVolume g,
      (Q x).adjoint = Q x ∧ (Q x).comp (Q x) = Q x ∧
        LinearMap.trace ℝ (TangentSpace model x) (Q x).toLinearMap = 1 := by
  classical
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let P : M → Prop := fun x ↦
    (Q x).adjoint = Q x ∧ (Q x).comp (Q x) = Q x ∧
      LinearMap.trace ℝ (TangentSpace model x) (Q x).toLinearMap = 1
  choose Ω hcenter ht hfiber using hlocal
  let S : M → Set M := fun p ↦
    (extChartAt model p).source ∩ (extChartAt model p) ⁻¹' (Ω p : Set Plane)
  have hS (p : M) : IsOpen (S p) :=
    (continuousOn_extChartAt (I := model) p).isOpen_inter_preimage
      (by simpa only [extChartAt_source] using (chartAt Plane p).open_source) (Ω p).isOpen
  have hcover : univ ⊆ ⋃ p : M, S p := by
    intro x _
    exact mem_iUnion.mpr ⟨x, mem_extChartAt_source x, hcenter x⟩
  obtain ⟨t, hcover⟩ := isCompact_univ.elim_finite_subcover S hS hcover
  have hpatch (p : M) : ∀ᵐ x ∂riemannianVolume g, x ∈ S p → P x := by
    apply realization_ae_patch g p (Ω p) P
    filter_upwards [hfiber p, ae_restrict_mem (Ω p).isOpen.measurableSet] with z hz hzΩ
    exact realization_fiber_intrinsic g p Q (ht p hzΩ) hz
  have hall : ∀ᵐ x ∂riemannianVolume g, ∀ p : {p // p ∈ t}, x ∈ S p.1 → P x :=
    ae_all_iff.mpr (fun p ↦ hpatch p.1)
  filter_upwards [hall] with x hx
  obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (hcover (mem_univ x))
  exact hx ⟨p, hp⟩ hxp

/-- Compatible cutoff-chart L3 projection limits determine one actual global
projection Q = (1 + v²)T + I/2, with literal chart coherence and convergence of
the entire given sequence in every finite intrinsic Lq, for real q ≥ 1. -/
public theorem exists_global_projection_limit_of_chart_limits (g : SmoothMetric M) :
  letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  ∀ (u : ℕ → M → ℝ) (v : M → ℝ) (a : TracefreeCompletion g .mass),
    Measurable v →
    (∀ n, ContMDiff model 𝓘(ℝ, ℝ) ∞ (u n) ∧ (criticalSet (u n)).Finite) →
    (∀ (p : M) (χ : C^∞⟮model, M; ℝ⟯)
      (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
      (Ω : TopologicalSpace.Opens Plane),
      IsCompact (closure (Ω : Set Plane)) →
      closure (Ω : Set Plane) ⊆ (extChartAt model p).target →
      (∀ z ∈ Ω, χ ((extChartAt model p).symm z) = 1) →
      let V := chartScalarLocalization p (fun x ↦ χ x * v x)
      let A : Plane → Plane →L[ℝ] Plane := tracefreeMassChart g p χ hs a
      let C : Plane → Plane →L[ℝ] Plane := fun z ↦
        (1 + V z ^ 2) • A z + (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ Plane
      Tendsto (fun n ↦ eLpNorm
        (endomorphismCoordinate p (gradientProjection (u n)) - C)
        3 (volume.restrict (Ω : Set Plane))) atTop (𝓝 0) ∧
      (∀ᵐ z ∂volume.restrict (Ω : Set Plane), C z ∈ chartProjectionFiber g p z)) →
    ∃ (T Q : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x),
      TracefreeCorrectionLpReview.MassRepresentative g a T ∧
      (∀ x, Q x = (1 + v x ^ 2) • T x +
        (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (TangentSpace model x)) ∧
      SectionChartMeasurable (F := Plane →L[ℝ] Plane) Q ∧
      (∀ᵐ x ∂riemannianVolume g,
        (Q x).adjoint = Q x ∧ (Q x).comp (Q x) = Q x ∧
        LinearMap.trace ℝ (TangentSpace model x) (Q x).toLinearMap = 1) ∧
      (∀ q : ℝ, 1 ≤ q →
        MemLp (tracefreeFieldMassNorm g Q) (ENNReal.ofReal q) (riemannianVolume g) ∧
        Tendsto (fun n ↦ eLpNorm
          (tracefreeFieldMassNorm g (fun x ↦ gradientProjection (u n) x - Q x))
          (ENNReal.ofReal q) (riemannianVolume g)) atTop (𝓝 0)) ∧
      ∀ (p : M) (χ : C^∞⟮model, M; ℝ⟯)
        (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
        (Ω : TopologicalSpace.Opens Plane),
        IsCompact (closure (Ω : Set Plane)) →
        closure (Ω : Set Plane) ⊆ (extChartAt model p).target →
        (∀ z ∈ Ω, χ ((extChartAt model p).symm z) = 1) →
        let V := chartScalarLocalization p (fun x ↦ χ x * v x)
        let A : Plane → Plane →L[ℝ] Plane := tracefreeMassChart g p χ hs a
        ∀ᵐ z ∂volume.restrict (Ω : Set Plane),
          endomorphismCoordinate p Q z =
            (1 + V z ^ 2) • A z + (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ Plane := by
  classical
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro u v a hv hu hlocal
  obtain ⟨T, hT⟩ := exists_tracefree_mass_representative g a
  let Q : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x := fun x ↦
    (1 + v x ^ 2) • T x + (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (TangentSpace model x)
  have hQm : SectionChartMeasurable (F := Plane →L[ℝ] Plane) Q :=
    realization_chart_measurable v hv T hT.1
  have hQproj : ∀ᵐ x ∂riemannianVolume g,
      (Q x).adjoint = Q x ∧ (Q x).comp (Q x) = Q x ∧
      LinearMap.trace ℝ (TangentSpace model x) (Q x).toLinearMap = 1 := by
    apply realization_intrinsic_ae g Q
    intro p
    obtain ⟨χ, Ω, hs, hp, hc, ht, hone⟩ := exists_realization_plateau p
    refine ⟨Ω, hp, subset_closure.trans ht, ?_⟩
    have hcoh := realization_chart_coherence g v a T hT p χ hs Ω
      (subset_closure.trans ht) hone
    filter_upwards [(hlocal p χ hs Ω hc ht hone).2, hcoh] with z hz heq
    exact heq.symm ▸ hz
  have hQlq := gradientProjection_tendsto_intrinsic_Lp_of_chart_L3 g u Q hu hQm hQproj (by
    intro p
    obtain ⟨χ, Ω, hs, hp, hc, ht, hone⟩ := exists_realization_plateau p
    refine ⟨Ω, hp, hc, ht, ?_⟩
    have hcoh := realization_chart_coherence g v a T hT p χ hs Ω
      (subset_closure.trans ht) hone
    have heq (n : ℕ) : eLpNorm
        (endomorphismCoordinate p (gradientProjection (u n)) - endomorphismCoordinate p Q)
        3 (volume.restrict (Ω : Set Plane)) =
        eLpNorm (endomorphismCoordinate p (gradientProjection (u n)) -
          (fun z ↦ (1 + chartScalarLocalization p (fun x ↦ χ x * v x) z ^ 2) •
            tracefreeMassChart g p χ hs a z +
              (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ Plane))
          3 (volume.restrict (Ω : Set Plane)) := by
      apply eLpNorm_congr_ae
      filter_upwards [hcoh] with z hz
      exact congrArg (endomorphismCoordinate p (gradientProjection (u n)) z - ·) hz
    simp_rw [heq]
    exact (hlocal p χ hs Ω hc ht hone).1)
  refine ⟨T, Q, hT, fun _ ↦ rfl, hQm, hQproj, hQlq, ?_⟩
  intro p χ hs Ω _hc ht hone
  exact realization_chart_coherence g v a T hT p χ hs Ω (subset_closure.trans ht) hone

end CriticalPoint
