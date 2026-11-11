module

public import CriticalPoint.Spectral.TracefreeFieldData
public import CriticalPoint.Geometry.ChartProjectionFiber
public import CriticalPoint.Analysis.TracefreeFiniteAtlas
import CriticalPoint.Geometry.RiemannianVolumeFinite
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.Tactic

/-!
# Intrinsic Lq convergence of gradient projections from chart L3 limits

On a compact Hausdorff smooth Borel surface with its original smooth metric,
local L3 convergence of actual gradient-projection coordinates to a
chart-measurable, almost-everywhere rank-one orthogonal projection Q implies
that Q belongs to every finite intrinsic Lq and that the entire given sequence
converges to Q there, for each real q ≥ 1. The functions defining the gradient
projections are smooth with finite critical sets. All norms are the actual
metric Hilbert–Schmidt norms `tracefreeFieldMassNorm g`, and integration uses
`riemannianVolume g` with exactly the bundle instance induced by g.

Finite critical sets give chart measurability of the original projections.
For self-adjoint fields, the square of the Hilbert–Schmidt norm is the trace
of the square, so its scalar measurability follows in actual Hom coordinates
without choosing a measurable orthonormal frame. Self-adjointness, idempotence
and trace one give norm one for Q; original projections have norm at most one,
including their zero values at critical points. Their difference is bounded
by two almost everywhere.

Each subsequence of a local L3 limit has an almost-everywhere convergent
subsequence. At each point, continuous inverse tangent conjugation transfers
that convergence to the intrinsic fiber norm. Absolute continuity for the
actual metric density transports the null set to the surface. The subsequence
criterion gives local convergence in measure for the whole sequence; a finite
open chart cover gives global convergence in measure. The bound by two and
finite Riemannian volume give uniform integrability at every finite exponent,
and Vitali convergence finishes the proof. Uniform metric comparison is not
needed for this pointwise transfer. Relative compactness of the given chart
neighborhoods is retained in the public interface.

Source: Gu–Yau, `critical-points.pdf`, Proposition 4.3, pp. 13–14, the bounded
projection and finite-volume convergence step. This is the intrinsic analytic
transfer used by the separate global realization of the chart limits.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Bundle Filter Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
noncomputable section
namespace CriticalPoint

attribute [local instance] finiteAtlasEndNormed finiteAtlasEndSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M]

omit [CompactSpace M] in
private theorem projection_chart_measurable (g : SmoothMetric M) (u : M → ℝ)
    (hu : ContMDiff model 𝓘(ℝ, ℝ) ∞ u) (hc : (criticalSet u).Finite) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    SectionChartMeasurable (F := Plane →L[ℝ] Plane) (gradientProjection u) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro p
  let e := trivializationAt (Plane →L[ℝ] Plane)
    (fun x : M ↦ TangentSpace model x →L[ℝ] TangentSpace model x) p
  apply measurable_of_countable_not_continuousAt
  apply (hc.countable.preimage (f := fun x : e.baseSet ↦ x.1) Subtype.val_injective).mono
  intro x hx
  by_contra hxc
  apply hx
  have h := (e.contMDiffAt_section_iff (IB := model) (n := ∞) x.2).mp
    (gradientProjection_contMDiffAt u hu hxc)
  exact h.continuousAt.comp continuous_subtype_val.continuousAt

omit [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem chart_measurable_sub
    (A B : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (hA : SectionChartMeasurable (F := Plane →L[ℝ] Plane) A)
    (hB : SectionChartMeasurable (F := Plane →L[ℝ] Plane) B) :
    SectionChartMeasurable (F := Plane →L[ℝ] Plane) (fun x ↦ A x - B x) := by
  intro p
  convert (hA p).sub (hB p) using 1
  funext x
  exact ((trivializationAt (Plane →L[ℝ] Plane)
    (fun x : M ↦ TangentSpace model x →L[ℝ] TangentSpace model x) p).linear ℝ x.2).map_sub _ _

private def projectionTrace : (Plane →L[ℝ] Plane) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.trace ℝ Plane).comp (ContinuousLinearMap.coeLM ℝ))

omit [T2Space M] in
private theorem trace_square_measurable
    (A : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (hA : SectionChartMeasurable (F := Plane →L[ℝ] Plane) A) :
    Measurable (fun x ↦ LinearMap.trace ℝ (TangentSpace model x)
      ((A x).comp (A x)).toLinearMap) := by
  let S : M → Set M := fun p ↦ (trivializationAt (Plane →L[ℝ] Plane)
    (fun x : M ↦ TangentSpace model x →L[ℝ] TangentSpace model x) p).baseSet
  have hm (p : M) : Measurable (fun x : S p ↦ LinearMap.trace ℝ (TangentSpace model x.1)
      ((A x.1).comp (A x.1)).toLinearMap) := by
    let e := trivializationAt (Plane →L[ℝ] Plane)
      (fun x : M ↦ TangentSpace model x →L[ℝ] TangentSpace model x) p
    let t := trivializationAt Plane (TangentSpace model : M → Type _) p
    have hc := projectionTrace.continuous.measurable.comp
      ((continuous_fst.clm_comp continuous_snd).measurable.comp ((hA p).prodMk (hA p)))
    convert hc using 1
    funext x
    have hx : x.1 ∈ t.baseSet := x.2.1
    let E := t.continuousLinearEquivAt ℝ x.1 hx
    change LinearMap.trace ℝ (TangentSpace model x.1) ((A x.1).comp (A x.1)).toLinearMap =
      LinearMap.trace ℝ Plane
        ((ContinuousLinearMap.inCoordinates Plane (TangentSpace model : M → Type _) Plane
          (TangentSpace model : M → Type _) p x.1 p x.1 (A x.1)).comp
        (ContinuousLinearMap.inCoordinates Plane (TangentSpace model : M → Type _) Plane
          (TangentSpace model : M → Type _) p x.1 p x.1 (A x.1))).toLinearMap
    rw [ContinuousLinearMap.inCoordinates_eq hx hx]
    have heq : (E.toContinuousLinearMap.comp ((A x.1).comp E.symm.toContinuousLinearMap)).comp
        (E.toContinuousLinearMap.comp ((A x.1).comp E.symm.toContinuousLinearMap)) =
        E.toContinuousLinearMap.comp (((A x.1).comp (A x.1)).comp E.symm.toContinuousLinearMap) := by
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        E.symm_apply_apply]
    rw [heq]
    exact (LinearMap.trace_conj' ((A x.1).comp (A x.1)).toLinearMap E.toLinearEquiv).symm
  have hS (p : M) : IsOpen (S p) :=
    (trivializationAt (Plane →L[ℝ] Plane)
      (fun x : M ↦ TangentSpace model x →L[ℝ] TangentSpace model x) p).open_baseSet
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover S hS (by
    intro x _
    exact mem_iUnion.mpr ⟨x, mem_baseSet_trivializationAt _ _ x⟩)
  intro s hs
  have he : (fun x ↦ LinearMap.trace ℝ (TangentSpace model x)
      ((A x).comp (A x)).toLinearMap) ⁻¹' s =
      ⋃ p ∈ t, S p ∩ (fun x ↦ LinearMap.trace ℝ (TangentSpace model x)
        ((A x).comp (A x)).toLinearMap) ⁻¹' s := by
    ext x
    constructor
    · intro hx
      obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (ht (mem_univ x))
      exact mem_iUnion₂.mpr ⟨p, hp, hxp, hx⟩
    · rintro hx
      obtain ⟨_, _, _, hxs⟩ := mem_iUnion₂.mp hx
      exact hxs
  rw [he]
  apply t.measurableSet_biUnion
  intro p _
  convert (hS p).measurableSet.subtype_image (hm p hs) using 1
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_image, Subtype.exists,
    exists_and_right, exists_eq_right]
  tauto

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem mass_norm_eq_trace (g : SmoothMetric M)
    (A : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x) (x : M) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    (A x).adjoint = A x → tracefreeFieldMassNorm g A x =
      Real.sqrt (LinearMap.trace ℝ (TangentSpace model x) ((A x).comp (A x)).toLinearMap) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro ha
  rw [tracefreeFieldMassNorm, LinearMap.trace_eq_sum_inner _ (tracefreeBasis g x)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change ‖A x _‖ ^ 2 = inner ℝ _ (A x (A x _))
  rw [← ha, ContinuousLinearMap.adjoint_inner_right, ha, real_inner_self_eq_norm_sq]

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem mass_norm_one (g : SmoothMetric M)
    (A : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x) (x : M) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    (A x).adjoint = A x → (A x).comp (A x) = A x →
    LinearMap.trace ℝ (TangentSpace model x) (A x).toLinearMap = 1 →
    tracefreeFieldMassNorm g A x = 1 := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro ha hi ht
  rw [mass_norm_eq_trace g A x ha, hi, ht, Real.sqrt_one]

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem mass_norm_sub_le (g : SmoothMetric M)
    (A B : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x) (x : M) :
    tracefreeFieldMassNorm g (fun x ↦ A x - B x) x ≤
      tracefreeFieldMassNorm g A x + tracefreeFieldMassNorm g B x := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let v : PiLp 2 (fun _ : Fin 2 ↦ TangentSpace model x) :=
    WithLp.toLp 2 (fun i ↦ A x (tracefreeBasis g x i))
  let w : PiLp 2 (fun _ : Fin 2 ↦ TangentSpace model x) :=
    WithLp.toLp 2 (fun i ↦ B x (tracefreeBasis g x i))
  have hn (z : PiLp 2 (fun _ : Fin 2 ↦ TangentSpace model x)) :
      Real.sqrt (∑ i, ‖z i‖ ^ 2) = ‖z‖ := by
    rw [← PiLp.norm_sq_eq_of_L2, Real.sqrt_sq (norm_nonneg z)]
  change Real.sqrt (∑ i, ‖(v - w) i‖ ^ 2) ≤
    Real.sqrt (∑ i, ‖v i‖ ^ 2) + Real.sqrt (∑ i, ‖w i‖ ^ 2)
  simpa only [hn] using norm_sub_le v w

private theorem intrinsic_ae_patch (g : SmoothMetric M) (p : M)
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

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem coordinate_tendsto_mass_zero (g : SmoothMetric M) (p : M)
    (A : ℕ → ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (B : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (z : Plane) (hz : z ∈ (extChartAt model p).target)
    (h : Tendsto (fun n ↦ endomorphismCoordinate p (A n) z) atTop
      (𝓝 (endomorphismCoordinate p B z))) :
    Tendsto (fun n ↦ tracefreeFieldMassNorm g (fun x ↦ A n x - B x)
      ((extChartAt model p).symm z)) atTop (𝓝 0) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let x := (extChartAt model p).symm z
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  have hx : x ∈ τ.baseSet := by
    simpa only [x, τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt model p).map_target hz
  let e := τ.continuousLinearEquivAt ℝ x hx
  have he (U : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x) :
      e.symm.toContinuousLinearMap.comp ((endomorphismCoordinate p U z).comp
        e.toContinuousLinearMap) = U x := by
    change e.symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.inCoordinates Plane (TangentSpace model : M → Type _)
        Plane (TangentSpace model : M → Type _) p x p x (U x)).comp
        e.toContinuousLinearMap) = _
    rw [ContinuousLinearMap.inCoordinates_eq hx hx]
    ext v
    change e.symm (e (U x (e.symm (e v)))) = U x v
    rw [e.symm_apply_apply, e.symm_apply_apply]
  have hc : Continuous (fun C : Plane →L[ℝ] Plane ↦
      e.symm.toContinuousLinearMap.comp (C.comp e.toContinuousLinearMap)) :=
    continuous_const.clm_comp (continuous_id.clm_comp continuous_const)
  have hf : Tendsto (fun n ↦ A n x) atTop (𝓝 (B x)) := by
    simpa only [Function.comp_def, he] using (hc.tendsto _).comp h
  have hd : Tendsto (fun n ↦ A n x - B x) atTop (𝓝 0) := by
    simpa using hf.sub_const (B x)
  have hs : Tendsto (fun n ↦ ∑ i, ‖(A n x - B x) (tracefreeBasis g x i)‖ ^ 2)
      atTop (𝓝 (∑ _i : Fin 2, (0 : ℝ))) := by
    apply tendsto_finsetSum
    intro i _
    simpa using ((continuous_id.clm_apply (continuous_const (y := tracefreeBasis g x i))).tendsto
      (0 : TangentSpace model x →L[ℝ] TangentSpace model x) |>.comp hd).norm.pow 2
  simpa only [tracefreeFieldMassNorm, Function.comp_def, Finset.sum_const_zero,
    Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp hs

/-- Local L3 convergence of actual gradient projections to an almost-everywhere
rank-one orthogonal projection implies whole-sequence intrinsic Lq convergence
for every real exponent q ≥ 1, with the original metric and volume. -/
public theorem gradientProjection_tendsto_intrinsic_Lp_of_chart_L3 (g : SmoothMetric M) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∀ (u : ℕ → M → ℝ)
      (Q : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x),
      (∀ n, ContMDiff model 𝓘(ℝ, ℝ) ∞ (u n) ∧ (criticalSet (u n)).Finite) →
      SectionChartMeasurable (F := Plane →L[ℝ] Plane) Q →
      (∀ᵐ x ∂riemannianVolume g,
        (Q x).adjoint = Q x ∧ (Q x).comp (Q x) = Q x ∧
        LinearMap.trace ℝ (TangentSpace model x) (Q x).toLinearMap = 1) →
      (∀ p : M, ∃ Ω : TopologicalSpace.Opens Plane,
        extChartAt model p p ∈ Ω ∧ IsCompact (closure (Ω : Set Plane)) ∧
        closure (Ω : Set Plane) ⊆ (extChartAt model p).target ∧
        Tendsto (fun n ↦ eLpNorm
          (endomorphismCoordinate p (gradientProjection (u n)) - endomorphismCoordinate p Q)
          3 (volume.restrict (Ω : Set Plane))) atTop (𝓝 0)) →
      ∀ q : ℝ, 1 ≤ q →
        MemLp (tracefreeFieldMassNorm g Q) (ENNReal.ofReal q) (riemannianVolume g) ∧
        Tendsto (fun n ↦ eLpNorm
          (tracefreeFieldMassNorm g (fun x ↦ gradientProjection (u n) x - Q x))
          (ENNReal.ofReal q) (riemannianVolume g)) atTop (𝓝 0) := by
  classical
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro u Q hu hQm hQ hlocal q hq
  let μ := riemannianVolume g
  let f : ℕ → M → ℝ := fun n ↦
    tracefreeFieldMassNorm g (fun x ↦ gradientProjection (u n) x - Q x)
  have hQone : tracefreeFieldMassNorm g Q =ᵐ[μ] (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [hQ] with x hx
    exact mass_norm_one g Q x hx.1 hx.2.1 hx.2.2
  have hfm (n : ℕ) : AEStronglyMeasurable (f n) μ := by
    have hm := (trace_square_measurable _ (chart_measurable_sub _ _
      (projection_chart_measurable g (u n) (hu n).1 (hu n).2) hQm)).sqrt.aestronglyMeasurable (μ := μ)
    apply hm.congr
    filter_upwards [hQ] with x hx
    exact (mass_norm_eq_trace g (fun y ↦ gradientProjection (u n) y - Q y) x (by
      rw [map_sub, gradientProjection_adjoint, hx.1])).symm
  have hPbound (n : ℕ) (x : M) :
      tracefreeFieldMassNorm g (gradientProjection (u n)) x ≤ 1 := by
    by_cases hx : x ∈ criticalSet (u n)
    · simp [tracefreeFieldMassNorm, gradientProjection_eq_zero_of_critical (u n) hx]
    · exact (mass_norm_one g _ x (gradientProjection_adjoint (u n) x)
        (gradientProjection_idempotent (u n) x) (trace_gradientProjection (u n) hx)).le
  have hfbound (n : ℕ) : ∀ᵐ x ∂μ, ‖f n x‖ ≤ 2 := by
    filter_upwards [hQone] with x hx
    have hle := mass_norm_sub_le g (gradientProjection (u n)) Q x
    have hnonneg : 0 ≤ f n x := Real.sqrt_nonneg _
    rw [Real.norm_of_nonneg hnonneg]
    change tracefreeFieldMassNorm g (fun x ↦ gradientProjection (u n) x - Q x) x ≤ 2
    rw [hx] at hle
    linarith [hPbound n x]
  choose Ω hcenter _hcompact htarget hconv using hlocal
  let S : M → Set M := fun p ↦
    (extChartAt model p).source ∩ (extChartAt model p) ⁻¹' (Ω p : Set Plane)
  have hS (p : M) : IsOpen (S p) :=
    (continuousOn_extChartAt (I := model) p).isOpen_inter_preimage
      (by simpa only [extChartAt_source] using (chartAt Plane p).open_source) (Ω p).isOpen
  have hpatch (p : M) : TendstoInMeasure (μ.restrict (S p)) f atTop (fun _ ↦ 0) := by
    apply (exists_seq_tendstoInMeasure_atTop_iff (fun n ↦ (hfm n).restrict)).mpr
    intro ns hns
    have hc := tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (3 : ℝ≥0∞) ≠ 0)
      ((hconv p).comp hns.tendsto_atTop)
    obtain ⟨ms, hms, hae⟩ := hc.exists_seq_tendsto_ae
    refine ⟨ms, hms, ?_⟩
    apply (ae_restrict_iff' (hS p).measurableSet).mpr
    apply intrinsic_ae_patch g p (Ω p)
    filter_upwards [hae, ae_restrict_mem (Ω p).isOpen.measurableSet] with z hz hzΩ
    exact coordinate_tendsto_mass_zero g p (fun n ↦ gradientProjection (u (ns (ms n))))
      Q z (htarget p (subset_closure hzΩ)) hz
  have hcover : univ ⊆ ⋃ p : M, S p := by
    intro x _
    exact mem_iUnion.mpr ⟨x, mem_extChartAt_source x, hcenter x⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover S hS hcover
  have hmeasure : TendstoInMeasure μ f atTop (fun _ ↦ 0) := by
    intro ε hε
    have hsum : Tendsto (fun n ↦ ∑ p ∈ t,
        (μ.restrict (S p)) {x | ε ≤ edist (f n x) 0}) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum t (fun p _ ↦ hpatch p ε hε)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ ↦ zero_le) (fun n ↦ ?_)
    let B : Set M := {x | ε ≤ edist (f n x) 0}
    have hB : B ⊆ ⋃ p ∈ t, B ∩ S p := by
      intro x hx
      obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (ht (mem_univ x))
      exact mem_iUnion₂.mpr ⟨p, hp, hx, hxp⟩
    calc
      μ B ≤ μ (⋃ p ∈ t, B ∩ S p) := measure_mono hB
      _ ≤ ∑ p ∈ t, μ (B ∩ S p) := measure_biUnion_finset_le _ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro p _
        rw [Measure.restrict_apply' (hS p).measurableSet]
  have hq1 : 1 ≤ ENNReal.ofReal q := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq
  have hui : UnifIntegrable f (ENNReal.ofReal q) μ := by
    apply (unifIntegrable_const hq1 ENNReal.ofReal_ne_top
      (memLp_const (2 : ℝ) : MemLp (fun _ : M ↦ (2 : ℝ)) (ENNReal.ofReal q) μ)).ae_mono hfm
    intro n
    filter_upwards [hfbound n] with x hx
    simpa only [← ofReal_norm, Real.norm_ofNat] using ENNReal.ofReal_le_ofReal hx
  refine ⟨(memLp_const (1 : ℝ)).ae_eq hQone.symm, ?_⟩
  simpa only [Pi.sub_def, sub_zero] using
    tendsto_Lp_finite_of_tendstoInMeasure hq1 ENNReal.ofReal_ne_top hfm
      (memLp_const (0 : ℝ) : MemLp (fun _ : M ↦ (0 : ℝ)) (ENNReal.ofReal q) μ) hui hmeasure

end CriticalPoint
