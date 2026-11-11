module

public import CriticalPoint.Spectral.TracefreeMassRealization
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Tactic

/-!
# Differences of measurable tracefree tensor fields

Two chart-measurable tangent endomorphism fields whose intrinsic
Hilbert--Schmidt norms belong to L2 and which are metric symmetric and trace
zero almost everywhere have a difference with the same properties. No
smoothness of either field is required.

The measurability argument uses actual Hom trivializations and invariance of
the trace under a change of basis. For an almost-everywhere symmetric field,
its squared Hilbert--Schmidt norm is the trace of its square. The triangle
inequality then gives the L2 assertion. Literal pairings against smooth
tracefree tests are integrable and commute with subtraction.
-/

public section
open Bundle MeasureTheory Filter Set
open scoped Manifold ContDiff Topology ENNReal
noncomputable section
namespace CriticalPoint
local instance normMeasEndNormed : NormedAddCommGroup (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance normMeasEndSpace : NormedSpace ℝ (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedSpace
section Generic
variable {B F : Type*} {E : B → Type*}
  [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B] [CompactSpace B]
  [TopologicalSpace F]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
private lemma measurable_of_finite_chart_restrictions {Z : Type*} [MeasurableSpace Z]
    (σ : B → Z) (hσ : ∀ p : B,
      Measurable (fun x : (trivializationAt F E p).baseSet ↦ σ x)) : Measurable σ := by
  let S : B → Set B := fun p ↦ (trivializationAt F E p).baseSet
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover S
    (fun p ↦ (trivializationAt F E p).open_baseSet) (by
      intro x _
      exact Set.mem_iUnion.mpr ⟨x, mem_baseSet_trivializationAt F E x⟩)
  intro s hs
  have he : σ ⁻¹' s = ⋃ p ∈ t, (S p ∩ σ ⁻¹' s) := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
      exact Set.mem_iUnion₂.mpr ⟨p, hp, hxp, hx⟩
    · intro x hx
      obtain ⟨p, _, _, hxs⟩ := Set.mem_iUnion₂.mp hx
      exact hxs
  rw [he]
  apply t.measurableSet_biUnion
  intro p _
  have hpre := hσ p hs
  have himage := ((trivializationAt F E p).open_baseSet.measurableSet).subtype_image hpre
  convert himage using 1
  ext x
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image, Subtype.exists, exists_and_right,
    exists_eq_right]
  tauto

end Generic
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M]
private def modelTrace : (Plane →L[ℝ] Plane) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ LinearMap.trace ℝ Plane A.toLinearMap
      map_add' := fun A B ↦ (LinearMap.trace ℝ Plane).map_add A.toLinearMap B.toLinearMap
      map_smul' := fun a A ↦ (LinearMap.trace ℝ Plane).map_smul a A.toLinearMap }

omit [T2Space M] in
private lemma measurable_trace_comp
    (g : SmoothMetric M)
    (A : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (hA : SectionChartMeasurable (F := Plane →L[ℝ] Plane) A)
    (V : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (hV : SectionChartMeasurable (F := Plane →L[ℝ] Plane) V) :
    Measurable (fun x ↦ LinearMap.trace ℝ (TangentSpace model x)
      ((V x).comp (A x)).toLinearMap) := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  apply measurable_of_finite_chart_restrictions
    (F := Plane →L[ℝ] Plane)
    (E := fun x : M ↦ TangentSpace model x →L[ℝ] TangentSpace model x)
  intro p
  let e := trivializationAt (Plane →L[ℝ] Plane)
    (fun x : M ↦ TangentSpace model x →L[ℝ] TangentSpace model x) p
  let t := trivializationAt Plane (TangentSpace model : M → Type _) p
  have hcomp : Measurable (fun x : e.baseSet ↦
      (e (TotalSpace.mk' (Plane →L[ℝ] Plane) x.1 (V x.1))).2.comp
        (e (TotalSpace.mk' (Plane →L[ℝ] Plane) x.1 (A x.1))).2) :=
    ((continuous_fst.clm_comp continuous_snd).measurable.comp ((hV p).prodMk (hA p)))
  have hm := modelTrace.continuous.measurable.comp hcomp
  convert hm using 1
  funext x
  have hx : x.1 ∈ t.baseSet := x.2.1
  change LinearMap.trace ℝ (TangentSpace model x.1) ((V x.1).comp (A x.1)).toLinearMap =
    LinearMap.trace ℝ Plane
      ((ContinuousLinearMap.inCoordinates Plane (TangentSpace model : M → Type _)
        Plane (TangentSpace model : M → Type _) p x.1 p x.1 (V x.1)).comp
      (ContinuousLinearMap.inCoordinates Plane (TangentSpace model : M → Type _)
        Plane (TangentSpace model : M → Type _) p x.1 p x.1 (A x.1))).toLinearMap
  rw [ContinuousLinearMap.inCoordinates_eq hx hx, ContinuousLinearMap.inCoordinates_eq hx hx]
  have hcancel := (t.continuousLinearEquivAt ℝ x.1 hx).symm_apply_apply
  have heq :
      ((t.continuousLinearEquivAt ℝ x.1 hx).toContinuousLinearMap.comp
        ((V x.1).comp (t.continuousLinearEquivAt ℝ x.1 hx).symm.toContinuousLinearMap)).comp
      ((t.continuousLinearEquivAt ℝ x.1 hx).toContinuousLinearMap.comp
        ((A x.1).comp (t.continuousLinearEquivAt ℝ x.1 hx).symm.toContinuousLinearMap)) =
      (t.continuousLinearEquivAt ℝ x.1 hx).toContinuousLinearMap.comp
        (((V x.1).comp (A x.1)).comp (t.continuousLinearEquivAt ℝ x.1 hx).symm.toContinuousLinearMap) := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hcancel]
  rw [heq]
  simpa only [LinearEquiv.conj_apply, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.comp_assoc, ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap,
    ContinuousLinearEquiv.toLinearEquiv_symm] using
    (LinearMap.trace_conj' ((V x.1).comp (A x.1)).toLinearMap
      (t.continuousLinearEquivAt ℝ x.1 hx).toLinearEquiv).symm


/-- A measurable symmetric field has measurable intrinsic Hilbert--Schmidt norm a.e. -/
theorem tracefreeFieldMassNorm_aestronglyMeasurable_of_isTracefreeAE
    (g : SmoothMetric M)
    (A : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (hA : SectionChartMeasurable (F := Plane →L[ℝ] Plane) A)
    (hSTF : TracefreeCorrectionLpReview.IsTracefreeAE g A) :
    AEStronglyMeasurable (tracefreeFieldMassNorm g A) (riemannianVolume g) := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hm := (measurable_trace_comp g A hA A hA).sqrt.aestronglyMeasurable
    (μ := riemannianVolume g)
  apply hm.congr
  filter_upwards [hSTF] with x hx
  dsimp only [tracefreeFieldMassNorm]
  congr 1
  rw [LinearMap.trace_eq_sum_inner _ (tracefreeBasis g x)]
  apply Finset.sum_congr rfl
  intro i _
  change inner ℝ (tracefreeBasis g x i) (A x (A x (tracefreeBasis g x i))) = _
  rw [← hx.1, real_inner_self_eq_norm_sq]

omit [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- Subtraction preserves chart measurability of actual tangent endomorphisms. -/
theorem sectionChartMeasurable_endomorphism_sub
    (A B : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (hA : SectionChartMeasurable (F := Plane →L[ℝ] Plane) A)
    (hB : SectionChartMeasurable (F := Plane →L[ℝ] Plane) B) :
    SectionChartMeasurable (F := Plane →L[ℝ] Plane) (fun x ↦ A x - B x) := by
  intro p
  let e := trivializationAt (Plane →L[ℝ] Plane)
    (fun x : M ↦ TangentSpace model x →L[ℝ] TangentSpace model x) p
  convert (hA p).sub (hB p) using 1
  funext x
  exact (e.linear ℝ x.2).map_sub (A x.1) (B x.1)

/-- Differences preserve metric symmetry and trace zero almost everywhere. -/
theorem TracefreeCorrectionLpReview.IsTracefreeAE.sub (g : SmoothMetric M)
    (A B : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (hA : TracefreeCorrectionLpReview.IsTracefreeAE g A)
    (hB : TracefreeCorrectionLpReview.IsTracefreeAE g B) :
    TracefreeCorrectionLpReview.IsTracefreeAE g (fun x ↦ A x - B x) := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  filter_upwards [hA, hB] with x hxA hxB
  constructor
  · intro v w
    simp only [sub_apply, inner_sub_left, inner_sub_right,
      hxA.1, hxB.1]
  · simp only [ContinuousLinearMap.toLinearMap_sub, map_sub, hxA.2, hxB.2, sub_self]

private def differenceHsEmbedding (g : SmoothMetric M) (x : M) :
    (TangentSpace model x →L[ℝ] TangentSpace model x) →ₗ[ℝ]
      PiLp 2 (fun _ : Fin 2 ↦ TangentSpace model x) where
  toFun A := WithLp.toLp 2 (fun i ↦ A (tracefreeBasis g x i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem differenceHsEmbedding_norm (g : SmoothMetric M)
    (A : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x) (x : M) :
    let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ‖differenceHsEmbedding g x (A x)‖ = tracefreeFieldMassNorm g A x := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  dsimp only
  rw [← Real.sqrt_sq (norm_nonneg (differenceHsEmbedding g x (A x))),
    PiLp.norm_sq_eq_of_L2]
  rfl

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- The intrinsic Hilbert--Schmidt norm obeys the pointwise difference bound. -/
theorem tracefreeFieldMassNorm_sub_le (g : SmoothMetric M)
    (A B : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x) (x : M) :
    tracefreeFieldMassNorm g (fun x ↦ A x - B x) x ≤
      tracefreeFieldMassNorm g A x + tracefreeFieldMassNorm g B x := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  simp only [← differenceHsEmbedding_norm, map_sub]
  exact norm_sub_le _ _

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- Literal smooth-test mass pairings are linear in the measurable field. -/
theorem tracefreeFieldMassPair_sub (g : SmoothMetric M)
    (A B : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (V : TracefreeSmooth g) (x : M) :
    tracefreeFieldMassPair g (fun x ↦ A x - B x) V x =
      tracefreeFieldMassPair g A V x - tracefreeFieldMassPair g B V x := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  simp only [tracefreeFieldMassPair, sub_apply,
    inner_sub_left, Finset.sum_sub_distrib]

/-- Every chart-measurable L2 field has integrable mass pairings with smooth tests. -/
theorem tracefreeFieldMassPair_integrable (g : SmoothMetric M)
    (A : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (hA : SectionChartMeasurable (F := Plane →L[ℝ] Plane) A)
    (hLA : MemLp (tracefreeFieldMassNorm g A) 2 (riemannianVolume g))
    (V : TracefreeSmooth g) :
    Integrable (tracefreeFieldMassPair g A V) (riemannianVolume g) := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hG : SectionChartMeasurable (F := Plane)
      (fun x : M ↦ (0 : TangentSpace model x)) := by
    intro p
    convert (measurable_const : Measurable
      (fun _ : (trivializationAt Plane (TangentSpace model : M → Type _) p).baseSet ↦
        (0 : Plane))) using 1
    funext x
    exact (trivializationAt Plane (TangentSpace model : M → Type _) p).linear ℝ x.2 |>.map_zero
  have hLG : MemLp (tracefreeFieldTangentNorm g
      (fun x : M ↦ (0 : TangentSpace model x))) 2 (riemannianVolume g) := by
    change MemLp (fun x : M ↦ ‖(0 : TangentSpace model x)‖) 2 (riemannianVolume g)
    simpa only [norm_zero] using
      (MemLp.zero' : MemLp (fun _ : M ↦ (0 : ℝ)) 2 (riemannianVolume g))
  obtain ⟨_, _, hdata⟩ := exists_unique_tracefreeFieldSolution g
  exact ((hdata A (fun x ↦ 0) hA hG hLA hLG).1 V).1

/-- Integrated smooth-test pairings commute with subtraction of L2 fields. -/
theorem tracefreeFieldMassPair_integral_sub (g : SmoothMetric M)
    (A B : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (hA : SectionChartMeasurable (F := Plane →L[ℝ] Plane) A)
    (hB : SectionChartMeasurable (F := Plane →L[ℝ] Plane) B)
    (hLA : MemLp (tracefreeFieldMassNorm g A) 2 (riemannianVolume g))
    (hLB : MemLp (tracefreeFieldMassNorm g B) 2 (riemannianVolume g))
    (V : TracefreeSmooth g) :
    Integrable (tracefreeFieldMassPair g (fun x ↦ A x - B x) V) (riemannianVolume g) ∧
    (∫ x, tracefreeFieldMassPair g (fun x ↦ A x - B x) V x ∂riemannianVolume g) =
      (∫ x, tracefreeFieldMassPair g A V x ∂riemannianVolume g) -
      (∫ x, tracefreeFieldMassPair g B V x ∂riemannianVolume g) := by
  have hAI := tracefreeFieldMassPair_integrable g A hA hLA V
  have hBI := tracefreeFieldMassPair_integrable g B hB hLB V
  have he : tracefreeFieldMassPair g (fun x ↦ A x - B x) V =
      fun x ↦ tracefreeFieldMassPair g A V x - tracefreeFieldMassPair g B V x :=
    funext (tracefreeFieldMassPair_sub g A B V)
  rw [he]
  exact ⟨hAI.sub hBI, integral_sub hAI hBI⟩

/-- The difference of actual measurable L2 symmetric tracefree fields has the same data. -/
theorem tracefreeFieldDifference_data (g : SmoothMetric M)
    (A B : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (hA : SectionChartMeasurable (F := Plane →L[ℝ] Plane) A)
    (hB : SectionChartMeasurable (F := Plane →L[ℝ] Plane) B)
    (hLA : MemLp (tracefreeFieldMassNorm g A) 2 (riemannianVolume g))
    (hLB : MemLp (tracefreeFieldMassNorm g B) 2 (riemannianVolume g))
    (hTA : TracefreeCorrectionLpReview.IsTracefreeAE g A)
    (hTB : TracefreeCorrectionLpReview.IsTracefreeAE g B) :
    SectionChartMeasurable (F := Plane →L[ℝ] Plane) (fun x ↦ A x - B x) ∧
    MemLp (tracefreeFieldMassNorm g (fun x ↦ A x - B x)) 2 (riemannianVolume g) ∧
    TracefreeCorrectionLpReview.IsTracefreeAE g (fun x ↦ A x - B x) := by
  have hm := sectionChartMeasurable_endomorphism_sub A B hA hB
  have ht := TracefreeCorrectionLpReview.IsTracefreeAE.sub g A B hTA hTB
  refine ⟨hm, ?_, ht⟩
  apply (hLA.add hLB).mono'
    (tracefreeFieldMassNorm_aestronglyMeasurable_of_isTracefreeAE g _ hm ht)
  exact Eventually.of_forall fun x ↦ by
    simpa only [Real.norm_eq_abs, tracefreeFieldMassNorm, abs_of_nonneg (Real.sqrt_nonneg _),
      Pi.add_apply] using tracefreeFieldMassNorm_sub_le g A B x

end CriticalPoint

