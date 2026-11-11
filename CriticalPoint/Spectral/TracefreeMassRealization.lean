module

public import CriticalPoint.Spectral.TracefreeFieldData
public import CriticalPoint.Analysis.TracefreeH1ChartLocalization
import CriticalPoint.Analysis.TracefreePairingRegularity
import CriticalPoint.Analysis.TracefreeChartRaw
import CriticalPoint.Spectral.TracefreeMassFieldCompleteness
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic

/-!
# Measurable representatives of the native tracefree mass

`TracefreeCorrectionLpReview.MassRepresentative` specifies an actual
chart-measurable tangent endomorphism with almost-everywhere metric symmetry and
zero trace, exact intrinsic Hilbert--Schmidt L2 norm, literal smooth integral
pairings, and compatibility with every genuine completed cutoff mass chart.
`MassRealization` quantifies this contract over the native mass completion.
Both use the original smooth metric and Riemannian volume.

`exists_tracefree_mass_representative` proves this realization for every native
mass completion element on the original compact Hausdorff smooth Borel surface.
Choose a sequence in the dense smooth mass range and apply the intrinsic L2
completeness theorem to obtain a chart-measurable field, strong L2 convergence,
and an almost-everywhere convergent subsequence in the actual tangent Hom fibers.
Fiber limits preserve symmetry and trace zero. The Hilbert--Schmidt reverse
triangle inequality gives the exact norm identity; Cauchy--Schwarz and Holder
pass the literal smooth pairings to the limit.

For each canonical cutoff chart, the positive genuine metric density transfers
surface almost-everywhere convergence to the chart target. Continuity of the
completed chart map, L2 subsequence convergence, and uniqueness of pointwise
limits identify its coordinates with the same actual tensor. The smooth
realization theorem provides the dense starting identities. Smooth pairings
determine the completed mass uniquely, and representatives of the same mass
have identical localized coordinate functions almost everywhere.

This is the measurable tensor realization behind Gu--Yau, `critical-points.pdf`,
Theorem 3.6, pp. 10--12. It assumes no PDE or smoothness of the completed tensor
and retains the exact original metric instance, norm, and Riemannian volume.
-/

@[expose] public section

open Bundle MeasureTheory Set Filter
open scoped Manifold ContDiff Topology ENNReal Classical
noncomputable section
namespace CriticalPoint

local instance massRealizationEndNormed : NormedAddCommGroup (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance massRealizationEndSpace : NormedSpace ℝ (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M]

namespace TracefreeCorrectionLpReview

/-- Exact fiberwise symmetry and zero trace, allowing measurable representatives. -/
def IsTracefreeAE (g : SmoothMetric M)
    (T : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x) : Prop :=
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  ∀ᵐ x ∂riemannianVolume g,
    (∀ v w : TangentSpace model x, inner ℝ (T x v) w = inner ℝ v (T x w)) ∧
    LinearMap.trace ℝ (TangentSpace model x) (T x).toLinearMap = 0

/-- A literal field realizing a native mass, with exact norm and chart coherence. -/
def MassRepresentative (g : SmoothMetric M) (z : TracefreeCompletion g .mass)
    (T : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x) : Prop :=
  SectionChartMeasurable (F := Plane →L[ℝ] Plane) T ∧
  MemLp (tracefreeFieldMassNorm g T) 2 (riemannianVolume g) ∧
  IsTracefreeAE g T ∧
  eLpNorm (tracefreeFieldMassNorm g T) 2 (riemannianVolume g) = ENNReal.ofReal ‖z‖ ∧
  (∀ V : TracefreeSmooth g,
    Integrable (tracefreeFieldMassPair g T V) (riemannianVolume g) ∧
    (∫ x, tracefreeFieldMassPair g T V x ∂riemannianVolume g) =
      inner ℝ z (tracefreeSmoothToCompletion g .mass V)) ∧
  (∀ (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source),
    ∀ᵐ y ∂(volume : Measure Plane), tracefreeMassChart g p χ hs z y =
      if y ∈ (extChartAt model p).target then
        χ ((extChartAt model p).symm y) • endomorphismCoordinate p T y else 0)

/-- Independently useful completion-to-field realization, without a dual PDE. -/
def MassRealization (g : SmoothMetric M) : Prop :=
  ∀ z : TracefreeCompletion g .mass,
    ∃ T : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x,
      MassRepresentative g z T

end TracefreeCorrectionLpReview

open TracefreeCorrectionLpReview

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private lemma smooth_mass_norm_eq (g : SmoothMetric M) (U : TracefreeSmooth g) :
    tracefreeFieldMassNorm g U.1 =
      fun x ↦ Real.sqrt (tracefreeIntegrand g .mass U U x) := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  funext x
  simp only [tracefreeFieldMassNorm, tracefreeIntegrand, tracefreeMassIntegrand,
    real_inner_self_eq_norm_sq]

/-- An actual smooth tensor realizes its own native mass, in every canonical chart. -/
theorem tracefreeMassRepresentative_smooth (g : SmoothMetric M) (U : TracefreeSmooth g) :
    MassRepresentative g (tracefreeSmoothToCompletion g .mass U) U.1 := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    let e := trivializationAt (Plane →L[ℝ] Plane)
      (fun x : M ↦ TangentSpace model x →L[ℝ] TangentSpace model x) p
    exact ((e.continuousOn.comp_continuous
      (U.1.contMDiff.continuous.comp continuous_subtype_val)
      (fun x ↦ e.mem_source.mpr x.2)).snd).measurable
  · rw [smooth_mass_norm_eq]
    exact tracefreeIntegrand_sqrt_memLp g .mass U
  · exact Eventually.of_forall fun x ↦ ⟨U.selfAdjoint g x, U.trace_zero g x⟩
  · rw [smooth_mass_norm_eq, eLpNorm_sqrt_tracefreeIntegrand]
    congr 1
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [tracefreeSmoothPart_norm_sq, ← real_inner_self_eq_norm_sq,
      tracefreeSmoothToCompletion_inner]
    rfl
  · intro V
    refine ⟨tracefreeIntegrand_integrable g .mass U V, ?_⟩
    exact (tracefreeSmoothToCompletion_inner g .mass U V).symm
  · intro p χ hs
    filter_upwards [tracefreeMassChart_smooth g p χ hs U] with y hy
    rw [hy]
    split_ifs with ht
    · exact tracefreeMassChartRaw_on_target g p χ U ht
    · exact tracefreeMassChartRaw_off_target g p χ U ht

/-- The literal smooth pairings determine the native mass uniquely. -/
theorem TracefreeCorrectionLpReview.MassRepresentative.mass_unique
    (g : SmoothMetric M) {z w : TracefreeCompletion g .mass}
    {T : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x}
    (hz : MassRepresentative g z T) (hw : MassRepresentative g w T) : z = w := by
  apply ext_inner_right ℝ
  intro a
  refine (tracefreeSmoothToCompletion_denseRange g .mass).induction_on a ?_ ?_
  · exact isClosed_eq (continuous_const.inner continuous_id)
      (continuous_const.inner continuous_id)
  · intro V
    exact (hz.2.2.2.2.1 V).2.symm.trans (hw.2.2.2.2.1 V).2

/-- All representatives of one mass have identical localized L2 classes. -/
theorem TracefreeCorrectionLpReview.MassRepresentative.chart_eq
    (g : SmoothMetric M) {z : TracefreeCompletion g .mass}
    {T S : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x}
    (hT : MassRepresentative g z T) (hS : MassRepresentative g z S)
    (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source) :
    (fun y ↦ if y ∈ (extChartAt model p).target then
      χ ((extChartAt model p).symm y) • endomorphismCoordinate p T y else 0)
      =ᵐ[volume] (fun y ↦ if y ∈ (extChartAt model p).target then
      χ ((extChartAt model p).symm y) • endomorphismCoordinate p S y else 0) := by
  filter_upwards [hT.2.2.2.2.2 p χ hs, hS.2.2.2.2.2 p χ hs] with y hyT hyS
  exact hyT.symm.trans hyS


private lemma ae_inverseChart (g : SmoothMetric M) (p : M) {P : M → Prop}
    (hP : ∀ᵐ x ∂riemannianVolume g, P x) :
    ∀ᵐ y ∂(volume : Measure Plane).restrict (extChartAt model p).target,
      P ((extChartAt model p).symm y) := by
  let e := extChartAt model p
  have ht : MeasurableSet e.target := (isOpen_extChartAt_target (I := model) p).measurableSet
  have hi : Measurable (fun y : e.target ↦ e.symm y) :=
    (continuousOn_extChartAt_symm (I := model) p).domRestrict.measurable
  have hvol : (riemannianVolume g).restrict e.source = metricChartVolume g p :=
    (Classical.choose_spec (existsUnique_riemannianVolume g).exists) p
  have hchart : ∀ᵐ x ∂metricChartVolume g p, P x := by
    rw [← hvol]
    exact ae_restrict_of_ae hP
  have hsub := ae_of_ae_map hi.aemeasurable hchart
  have hw : ∀ᵐ y ∂(((volume : Measure Plane).restrict e.target).withDensity
      (fun y ↦ ENNReal.ofReal (metricDensity g p y))).restrict e.target,
        P (e.symm y) := (ae_restrict_iff_subtype ht).2 hsub
  rw [restrict_withDensity ht, Measure.restrict_restrict_of_subset (Subset.rfl)] at hw
  have hd : AEMeasurable (fun y ↦ ENNReal.ofReal (metricDensity g p y))
      ((volume : Measure Plane).restrict e.target) :=
    aemeasurable_restrict_of_measurable_subtype ht
      (metricDensity_pos_and_contDiffOn g p).2.continuousOn.domRestrict.measurable.ennreal_ofReal
  apply (withDensity_absolutelyContinuous' hd ?_).ae_le hw
  filter_upwards [ae_restrict_mem ht] with y hy
  exact (ENNReal.ofReal_pos.mpr ((metricDensity_pos_and_contDiffOn g p).1 y hy)).ne'

private lemma mass_chart_of_smooth_ae_limit (g : SmoothMetric M)
    (U : ℕ → TracefreeSmooth g) (z : TracefreeCompletion g .mass)
    (hz : Tendsto (fun n ↦ tracefreeSmoothToCompletion g .mass (U n)) atTop (𝓝 z))
    (T : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (hT : ∀ᵐ x ∂riemannianVolume g, Tendsto (fun n ↦ (U n).1 x) atTop (𝓝 (T x)))
    (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source) :
    ∀ᵐ y ∂(volume : Measure Plane), tracefreeMassChart g p χ hs z y =
      if y ∈ (extChartAt model p).target then
        χ ((extChartAt model p).symm y) • endomorphismCoordinate p T y else 0 := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hchart := (tracefreeMassChart g p χ hs).continuous.tendsto z |>.comp hz
  obtain ⟨φ, hφ, hφae⟩ := (tendstoInMeasure_of_tendsto_Lp hchart).exists_seq_tendsto_ae
  have hraw : ∀ᵐ y ∂(volume : Measure Plane), ∀ n : ℕ,
      tracefreeMassChart g p χ hs (tracefreeSmoothToCompletion g .mass (U (φ n))) y =
        tracefreeMassChartRaw g p χ (U (φ n)) y :=
    ae_all_iff.mpr (fun n ↦ tracefreeMassChart_smooth g p χ hs (U (φ n)))
  filter_upwards [hφae, hraw, ae_imp_of_ae_restrict (ae_inverseChart g p hT)]
    with y hy hrawy hlocal
  have hrawlim : Tendsto (fun n ↦ tracefreeMassChartRaw g p χ (U (φ n)) y)
      atTop (𝓝 (tracefreeMassChart g p χ hs z y)) := by
    simpa only [Function.comp_apply, hrawy] using hy
  apply tendsto_nhds_unique hrawlim
  by_cases hyt : y ∈ (extChartAt model p).target
  · simp only [ite_eq_left hyt, tracefreeMassChartRaw_on_target g p χ _ hyt]
    have hc : Continuous (fun A : TangentSpace model ((extChartAt model p).symm y) →L[ℝ]
        TangentSpace model ((extChartAt model p).symm y) ↦
        ContinuousLinearMap.inCoordinates Plane (TangentSpace model : M → Type _)
          Plane (TangentSpace model : M → Type _) p ((extChartAt model p).symm y)
          p ((extChartAt model p).symm y) A) := by
      change Continuous (fun A : TangentSpace model ((extChartAt model p).symm y) →L[ℝ]
        TangentSpace model ((extChartAt model p).symm y) ↦
        ((trivializationAt Plane (TangentSpace model : M → Type _) p).continuousLinearMapAt ℝ
          ((extChartAt model p).symm y)).comp
          (A.comp ((trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ
            ((extChartAt model p).symm y))))
      exact continuous_const.clm_comp (continuous_id.clm_comp continuous_const)
    exact tendsto_const_nhds.smul (hc.continuousAt.tendsto.comp ((hlocal hyt).comp hφ.tendsto_atTop))
  · simp only [ite_eq_right hyt, tracefreeMassChartRaw_off_target g p χ _ hyt]
    exact tendsto_const_nhds

private lemma tracefree_ae_of_smooth_ae_limit (g : SmoothMetric M)
    (U : ℕ → TracefreeSmooth g)
    (T : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (hT : ∀ᵐ x ∂riemannianVolume g, Tendsto (fun n ↦ (U n).1 x) atTop (𝓝 (T x))) :
    IsTracefreeAE g T := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  filter_upwards [hT] with x hx
  have hev (v : TangentSpace model x) :
      Tendsto (fun n ↦ (U n).1 x v) atTop (𝓝 (T x v)) :=
    (continuous_id.clm_apply (continuous_const (y := v))).continuousAt.tendsto.comp hx
  constructor
  · intro v w
    have hv := (hev v).inner (𝕜 := ℝ) (tendsto_const_nhds (x := w))
    have hw := (tendsto_const_nhds (x := v)).inner (𝕜 := ℝ) (hev w)
    exact tendsto_nhds_unique (by simpa only [(U _).selfAdjoint g x v w] using hv) hw
  · have htrace : Tendsto (fun n ↦ LinearMap.trace ℝ (TangentSpace model x)
        ((U n).1 x).toLinearMap) atTop
        (𝓝 (LinearMap.trace ℝ (TangentSpace model x) (T x).toLinearMap)) := by
      simp only [LinearMap.trace_eq_sum_inner _ (tracefreeBasis g x)]
      exact tendsto_finsetSum _ (fun i _ ↦ tendsto_const_nhds.inner
        (hev _))
    exact (tendsto_nhds_unique htrace (by
      simpa only [(U _).trace_zero g x] using (tendsto_const_nhds :
        Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0))))

private lemma hs_reverse_triangle {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : Fin 2 → E) (A B : E →L[ℝ] E) :
    |Real.sqrt (∑ i, ‖A (b i)‖ ^ 2) - Real.sqrt (∑ i, ‖B (b i)‖ ^ 2)| ≤
      Real.sqrt (∑ i, ‖(A - B) (b i)‖ ^ 2) := by
  let av : PiLp 2 (fun _ : Fin 2 ↦ E) := WithLp.toLp 2 (fun i ↦ A (b i))
  let bv : PiLp 2 (fun _ : Fin 2 ↦ E) := WithLp.toLp 2 (fun i ↦ B (b i))
  simpa only [PiLp.norm_eq_of_L2, PiLp.sub_apply, PiLp.toLp_apply,
    sub_apply, av, bv] using abs_norm_sub_norm_le av bv

private lemma hs_pair_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : Fin 2 → E) : |∑ i, inner ℝ (a i) (b i)| ≤
      Real.sqrt (∑ i, ‖a i‖ ^ 2) * Real.sqrt (∑ i, ‖b i‖ ^ 2) := by
  let av : PiLp 2 (fun _ : Fin 2 ↦ E) := WithLp.toLp 2 a
  let bv : PiLp 2 (fun _ : Fin 2 ↦ E) := WithLp.toLp 2 b
  simpa only [PiLp.norm_eq_of_L2, PiLp.inner_apply, Real.norm_eq_abs,
    PiLp.toLp_apply, av, bv] using norm_inner_le_norm (𝕜 := ℝ) av bv

private lemma representative_of_strong_smooth_limit (g : SmoothMetric M)
    (U : ℕ → TracefreeSmooth g) (z : TracefreeCompletion g .mass)
    (hz : Tendsto (fun n ↦ tracefreeSmoothToCompletion g .mass (U n)) atTop (𝓝 z))
    (T : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (hm : SectionChartMeasurable (F := Plane →L[ℝ] Plane) T)
    (hL : MemLp (tracefreeFieldMassNorm g T) 2 (riemannianVolume g))
    (hT : ∀ᵐ x ∂riemannianVolume g, Tendsto (fun n ↦ (U n).1 x) atTop (𝓝 (T x)))
    (he : ∀ n, MemLp (tracefreeFieldMassNorm g (fun x ↦ (U n).1 x - T x)) 2
      (riemannianVolume g))
    (he0 : Tendsto (fun n ↦ eLpNorm
      (tracefreeFieldMassNorm g (fun x ↦ (U n).1 x - T x)) 2 (riemannianVolume g))
      atTop (𝓝 0)) : MassRepresentative g z T := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hUn (n : ℕ) := (tracefreeMassRepresentative_smooth g (U n)).2.1
  have hrev (n : ℕ) (x : M) :
      ‖tracefreeFieldMassNorm g (U n).1 x - tracefreeFieldMassNorm g T x‖ ≤
        ‖tracefreeFieldMassNorm g (fun x ↦ (U n).1 x - T x) x‖ := by
    simpa only [Real.norm_eq_abs, tracefreeFieldMassNorm,
      abs_of_nonneg (Real.sqrt_nonneg _)] using
      hs_reverse_triangle (tracefreeBasis g x) ((U n).1 x) (T x)
  have hN0 : Tendsto (fun n ↦ eLpNorm
      (tracefreeFieldMassNorm g (U n).1 - tracefreeFieldMassNorm g T) 2
        (riemannianVolume g)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he0
      (fun _ ↦ zero_le) (fun n ↦ eLpNorm_mono_ae
      ((hUn n).aestronglyMeasurable.sub hL.aestronglyMeasurable)
      (Eventually.of_forall (hrev n)))
  have hNlim := (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
    (fun n ↦ tracefreeFieldMassNorm g (U n).1) hUn (tracefreeFieldMassNorm g T) hL).2 hN0
  have hUnorm (n : ℕ) : ‖(hUn n).toLp _‖ =
      ‖tracefreeSmoothToCompletion g .mass (U n)‖ := by
    rw [Lp.norm_toLp, (tracefreeMassRepresentative_smooth g (U n)).2.2.2.1,
      ENNReal.toReal_ofReal (norm_nonneg _)]
  have hnorm : ‖hL.toLp _‖ = ‖z‖ :=
    tendsto_nhds_unique (by simpa only [hUnorm] using hNlim.norm) hz.norm
  refine ⟨hm, hL, tracefree_ae_of_smooth_ae_limit g U T hT, ?_, ?_, ?_⟩
  · rw [← Lp.enorm_toLp hL, ← ofReal_norm, hnorm]
  · intro V
    have hV := (tracefreeMassRepresentative_smooth g V).2.1
    have hpair_lim : ∀ᵐ x ∂riemannianVolume g,
        Tendsto (fun n ↦ tracefreeFieldMassPair g (U n).1 V x) atTop
          (𝓝 (tracefreeFieldMassPair g T V x)) := by
      filter_upwards [hT] with x hx
      apply tendsto_finsetSum
      intro i _
      apply Filter.Tendsto.inner _ tendsto_const_nhds
      exact (continuous_id.clm_apply (continuous_const (y := tracefreeBasis g x i))).continuousAt.tendsto.comp hx
    have hpairm : AEStronglyMeasurable (tracefreeFieldMassPair g T V) (riemannianVolume g) :=
      aestronglyMeasurable_of_tendsto_ae atTop
        (fun n ↦ (tracefreeIntegrand_continuous g .mass (U n) V).aestronglyMeasurable) hpair_lim
    have hbound (A : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x) (x : M) :
        ‖tracefreeFieldMassPair g A V x‖ ≤
          ‖tracefreeFieldMassNorm g A x‖ * ‖tracefreeFieldMassNorm g V.1 x‖ := by
      simpa only [Real.norm_eq_abs, tracefreeFieldMassNorm, tracefreeFieldMassPair,
        abs_of_nonneg (Real.sqrt_nonneg _)] using hs_pair_bound
          (fun i ↦ A x (tracefreeBasis g x i)) (fun i ↦ V.1 x (tracefreeBasis g x i))
    have hint : Integrable (tracefreeFieldMassPair g T V) (riemannianVolume g) :=
      (hL.norm.integrable_mul hV.norm).mono' hpairm (Eventually.of_forall (hbound T))
    refine ⟨hint, ?_⟩
    have hdiff (n : ℕ) : tracefreeFieldMassPair g (U n).1 V - tracefreeFieldMassPair g T V =
        tracefreeFieldMassPair g (fun x ↦ (U n).1 x - T x) V := by
      funext x
      simp only [Pi.sub_apply, tracefreeFieldMassPair, sub_apply, inner_sub_left,
        Finset.sum_sub_distrib]
    have hq (n : ℕ) : eLpNorm
        (tracefreeFieldMassPair g (U n).1 V - tracefreeFieldMassPair g T V) 1
          (riemannianVolume g) ≤
        eLpNorm (tracefreeFieldMassNorm g (fun x ↦ (U n).1 x - T x)) 2
          (riemannianVolume g) * eLpNorm (tracefreeFieldMassNorm g V.1) 2
          (riemannianVolume g) := by
      have hdm := (tracefreeIntegrand_continuous g .mass (U n) V).aestronglyMeasurable.sub hpairm
      apply (eLpNorm_mono_ae hdm (g := fun x ↦
        tracefreeFieldMassNorm g (fun x ↦ (U n).1 x - T x) x * tracefreeFieldMassNorm g V.1 x)
        (Eventually.of_forall ?_)).trans
      · exact eLpNorm_smul_le_mul_eLpNorm (he n).aestronglyMeasurable hV.aestronglyMeasurable
      · intro x
        change ‖(tracefreeFieldMassPair g (U n).1 V - tracefreeFieldMassPair g T V) x‖ ≤ _
        rw [hdiff, norm_mul]
        exact hbound _ x
    have hpair0 : Tendsto (fun n ↦ eLpNorm
        (tracefreeFieldMassPair g (U n).1 V - tracefreeFieldMassPair g T V) 1
          (riemannianVolume g)) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _
        (fun _ ↦ zero_le) hq
      simpa only [zero_mul] using ENNReal.Tendsto.mul_const he0 (Or.inr hV.eLpNorm_ne_top)
    have hintlim := tendsto_integral_of_L1' (tracefreeFieldMassPair g T V)
      (Eventually.of_forall (fun n ↦ tracefreeIntegrand_integrable g .mass (U n) V)) hpair0
    have hnative : Tendsto (fun n ↦ ∫ x, tracefreeFieldMassPair g (U n).1 V x
        ∂riemannianVolume g) atTop
        (𝓝 (inner ℝ z (tracefreeSmoothToCompletion g .mass V))) := by
      have hi := hz.inner (𝕜 := ℝ) (tendsto_const_nhds (x := tracefreeSmoothToCompletion g .mass V))
      simpa only [tracefreeSmoothToCompletion_inner, tracefreePair, tracefreeIntegrand,
        tracefreeMassIntegrand, tracefreeFieldMassPair] using hi
    exact tendsto_nhds_unique hintlim hnative
  · exact mass_chart_of_smooth_ae_limit g U z hz T hT


/-- Every native mass completion element has an actual measurable tensor
representative with exact intrinsic norm, smooth pairings, and cutoff charts. -/
theorem exists_tracefree_mass_representative (g : SmoothMetric M) :
    MassRealization g := by
  intro z
  obtain ⟨a, ha, halim⟩ := mem_closure_iff_seq_limit.mp
    ((tracefreeSmoothToCompletion_denseRange g .mass) z)
  choose U hU using ha
  have hUlim : Tendsto (fun n ↦ tracefreeSmoothToCompletion g .mass (U n)) atTop (𝓝 z) := by
    simpa only [hU] using halim
  obtain ⟨T, hm, hL, he, he0, φ, hφ, hT⟩ :=
    exists_tracefree_mass_cauchy_limit g U hUlim.cauchySeq
  exact ⟨T, representative_of_strong_smooth_limit g (fun n ↦ U (φ n)) z
    (hUlim.comp hφ.tendsto_atTop) T hm hL hT (fun n ↦ he (φ n))
      (he0.comp hφ.tendsto_atTop)⟩


end CriticalPoint
