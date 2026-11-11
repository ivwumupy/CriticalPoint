module

public import CriticalPoint.Asymptotics.OriginalLogEnergyLimit
import CriticalPoint.Geometry.SingularAuxiliaryMeasurability
public import CriticalPoint.Asymptotics.FiniteCriticalTensorCorrection
public import CriticalPoint.Geometry.FiniteCriticalLocalizedProjectionDifferenceDecay
import CriticalPoint.Analysis.TensorCoordinateMeasurability
public import CriticalPoint.Spectral.WeightedAuxiliaryVariationalSolution
import CriticalPoint.Spectral.TracefreeH1Compactness
import CriticalPoint.Analysis.WeakH1StrongLimit
public import CriticalPoint.Analysis.TracefreeH1ChartLocalization
import CriticalPoint.Analysis.TracefreeFiniteAtlas
import CriticalPoint.Analysis.PositiveWeightProjectionLimit
import CriticalPoint.Geometry.LocalizedProjectionDifferenceDecay
public import CriticalPoint.Geometry.ChartProjectionFiber
import CriticalPoint.Geometry.MetricChartUniformBounds
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Projection limits from measurable auxiliary tensors

Finite critical sets and genuine bounded H1 corrections suffice for the native
projection-limit construction. The correction error is given for literal raw
coordinate fields; the auxiliary tensor need not be smooth at energy-zero
points. Positive weighted recovery retains the same scalar limit, one common
mass subsequence and the exact chart projection fibers.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

public section

open Bundle Filter MeasureTheory Set
open scoped Manifold ContDiff Topology ENNReal
noncomputable section
namespace CriticalPoint
namespace FiniteCriticalProjectionLimit

attribute [local instance] finiteAtlasEndNormed finiteAtlasEndSpace
  finiteAtlasDerivativeEndNormed finiteAtlasDerivativeEndSpace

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

private theorem tendsto_threeHalves_of_two {E : Type*} [NormedAddCommGroup E]
    {μ : Measure Plane} [IsFiniteMeasure μ] {F : ℕ → Plane → E}
    (hF : ∀ n, AEStronglyMeasurable (F n) μ)
    (h : Tendsto (fun n ↦ eLpNorm (F n) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (F n) (3 / 2) μ) atTop (𝓝 0) := by
  have hc : μ univ ^ (1 / (3 / 2 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) ≠ ⊤ := by
    apply ENNReal.rpow_ne_top_of_nonneg
    · norm_num
    · exact measure_ne_top _ _
  have hl := ENNReal.Tendsto.mul_const h (Or.inr hc)
  simp only [zero_mul] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
    (fun _ ↦ bot_le) (fun n ↦
      eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by
        apply (ENNReal.div_le_iff (by norm_num) (by norm_num)).2
        norm_num) (hF n))

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

private theorem chart_weak_limit (g : SmoothMetric M) (p : M)
    (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (B : ℕ → TracefreeH1 g) {H : ℝ} (hB : ∀ n, ‖B n‖ ≤ H)
    {a : TracefreeCompletion g .mass}
    (ha : Tendsto (fun n ↦ tracefreeH1Mass g (B n)) atTop (𝓝 a)) :
    ∃ K : Plane → Plane →L[ℝ] Plane →L[ℝ] Plane,
      MemLp K 2 volume ∧
      ∀ (ell : (Plane →L[ℝ] Plane) →L[ℝ] ℝ) (d : Plane)
        (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤),
        (∫ z, ell (tracefreeMassChart g p χ hs a z) * fderiv ℝ (ψ : Plane → ℝ) z d) =
          -(∫ z, ell (K z d) * ψ z) := by
  let L := (tracefreeMassChart g p χ hs).comp (tracefreeH1Mass g)
  let N := (tracefreeDerivativeChart g p χ hs).comp (tracefreeH1Derivative g)
  let R := (tracefreeMassChartCorrection g p χ hs).comp (tracefreeH1Mass g)
  let D := N + R
  have hl : Tendsto (fun n ↦ L (B n)) atTop (𝓝 (tracefreeMassChart g p χ hs a)) :=
    ((tracefreeMassChart g p χ hs).continuous.tendsto a).comp ha
  apply exists_weak_derivative_of_strongL2_limit
    (fun n ↦ (L (B n) : Plane → Plane →L[ℝ] Plane))
    (fun n ↦ (D (B n) : Plane → Plane →L[ℝ] Plane →L[ℝ] Plane))
    (B := ENNReal.ofReal (‖D‖ * H)) ENNReal.ofReal_ne_top
    (fun n ↦ Lp.memLp (L (B n))) (fun n ↦ Lp.memLp (D (B n)))
    (Lp.memLp _) ?_ ?_
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hl)
  · intro n ell d ψ
    dsimp only [L, ContinuousLinearMap.comp_apply]
    rw [tracefreeH1Chart_weakDerivative_functional g p χ hs (B n) ell d ψ]
    congr 1
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add (N (B n)) (R (B n))] with z hz
    change ell ((N (B n) z + R (B n) z) d) * ψ z =
      ell ((N (B n) + R (B n)) z d) * ψ z
    rw [hz]
    rfl
  · intro n
    rw [← Lp.enorm_def, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal
      ((D.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hB n) (norm_nonneg D)))

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem coordinate_weighted (g : SmoothMetric M) (p : M)
    (u : M → ℝ) (lam : ℝ) {z : Plane} (hz : z ∈ (extChartAt model p).target) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    endomorphismCoordinate p (weightedAuxiliaryTensor u lam) z =
      auxiliaryTensorWeight (Real.log (energy lam (u ((extChartAt model p).symm z))
        (gradient u ((extChartAt model p).symm z)))) •
      (endomorphismCoordinate p (auxiliaryTensor u lam) z -
        (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ Plane) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hx : (extChartAt model p).symm z ∈
      (trivializationAt Plane (TangentSpace model : M → Type _) p).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt model p).map_target hz
  apply ContinuousLinearMap.ext
  intro w
  simp only [endomorphismCoordinate_apply, weightedAuxiliaryTensor,
    smul_apply, sub_apply, map_smul, map_sub,
    ContinuousLinearMap.id_apply, Trivialization.continuousLinearMapAt_symmL _ hx]

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem coordinate_difference (g : SmoothMetric M) (p : M)
    (u : M → ℝ) (lam : ℝ) (z : Plane) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    endomorphismCoordinate p (fun x ↦
      auxiliaryTensorWeight (Real.log (energy lam (u x) (gradient u x))) •
        (auxiliaryTensor u lam x - gradientProjection u x)) z =
      auxiliaryTensorWeight (Real.log (energy lam (u ((extChartAt model p).symm z))
        (gradient u ((extChartAt model p).symm z)))) •
      (endomorphismCoordinate p (auxiliaryTensor u lam) z -
        endomorphismCoordinate p (gradientProjection u) z) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  apply ContinuousLinearMap.ext
  intro w
  simp only [endomorphismCoordinate_apply, smul_apply,
    sub_apply, map_smul, map_sub]

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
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

end FiniteCriticalProjectionLimit

open FiniteCriticalProjectionLimit

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M]

attribute [local instance] finiteAtlasEndNormed finiteAtlasEndSpace
  finiteAtlasDerivativeEndNormed finiteAtlasDerivativeEndSpace

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 800000 in
/-- Genuine bounded H1 corrections with vanishing cutoff mass errors yield one
native mass subsequence and the original local gradient-projection limits. -/
theorem exists_finite_critical_projection_limit_of_correction (g : SmoothMetric M) :
  letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  ∀ (u : ℕ → M → ℝ) (lam : ℕ → ℝ),
    (∀ n, IsEigenfunction (u n) (lam n)) → (∀ n, 0 < lam n) →
    (∀ n, (criticalSet (u n)).Finite) →
  ∀ (v : M → ℝ), Measurable v →
    Tendsto (fun n ↦ eLpNorm
      ((fun x ↦ Real.log (energy (lam n) (u n x) (gradient (u n) x))) - v)
      3 (riemannianVolume g)) atTop (𝓝 0) →
  ∀ (B : ℕ → TracefreeH1 g) (Hbound : ℝ),
    (∀ n, ‖B n‖ ≤ Hbound) →
    (∀ (p : M) (χ : C^∞⟮model, M; ℝ⟯)
      (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
      (Ω : TopologicalSpace.Opens Plane),
      IsCompact (closure (Ω : Set Plane)) →
      closure (Ω : Set Plane) ⊆ (extChartAt model p).target →
      (∀ z ∈ Ω, χ ((extChartAt model p).symm z) = 1) →
      Tendsto (fun n ↦ eLpNorm
        (endomorphismCoordinate p (weightedAuxiliaryTensor (u n) (lam n)) -
          (tracefreeMassChart g p χ hs (tracefreeH1Mass g (B n)) :
            Plane → Plane →L[ℝ] Plane)) (3 / 2) (volume.restrict (Ω : Set Plane)))
        atTop (𝓝 0)) →
    (∀ (p : M) (χ : C^∞⟮model, M; ℝ⟯)
      (_hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source),
      let E : ℕ → Plane → Plane →L[ℝ] Plane := fun n z ↦
        chartScalarLocalization p (χ : M → ℝ) z • endomorphismCoordinate p
          (fun x ↦ auxiliaryTensorWeight
            (Real.log (energy (lam n) (u n x) (gradient (u n) x))) •
            (auxiliaryTensor (u n) (lam n) x - gradientProjection (u n) x)) z
      (∀ n, AEStronglyMeasurable (E n) volume) ∧
      Tendsto (fun n ↦ eLpNorm (E n) (3 / 2) volume) atTop (𝓝 0)) →
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ a : TracefreeCompletion g .mass,
      Tendsto (fun n ↦ tracefreeH1Mass g (B (σ n))) atTop (𝓝 a) ∧
      ∀ (p : M) (χ : C^∞⟮model, M; ℝ⟯)
        (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
        (Ω : TopologicalSpace.Opens Plane),
        IsCompact (closure (Ω : Set Plane)) →
        closure (Ω : Set Plane) ⊆ (extChartAt model p).target →
        (∀ z ∈ Ω, χ ((extChartAt model p).symm z) = 1) →
      let V := chartScalarLocalization p (fun x ↦ χ x * v x)
      let A : Plane → Plane →L[ℝ] Plane := tracefreeMassChart g p χ hs a
      let C : Plane → Plane →L[ℝ] Plane := fun z ↦
        (1 + V z ^ 2) • A z + (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ Plane
      ∃ K : Plane → Plane →L[ℝ] Plane →L[ℝ] Plane,
        MemLp K 2 volume ∧
        (∀ (ell : (Plane →L[ℝ] Plane) →L[ℝ] ℝ) (d : Plane)
          (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤),
          (∫ z, ell (A z) * fderiv ℝ (ψ : Plane → ℝ) z d) =
            -(∫ z, ell (K z d) * ψ z)) ∧
        MemLp C 3 (volume.restrict (Ω : Set Plane)) ∧
        Tendsto (fun n ↦ eLpNorm
          (endomorphismCoordinate p (weightedAuxiliaryTensor (u (σ n)) (lam (σ n))) - A)
          (3 / 2) (volume.restrict (Ω : Set Plane))) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ eLpNorm
          (endomorphismCoordinate p (gradientProjection (u (σ n))) - C)
          3 (volume.restrict (Ω : Set Plane))) atTop (𝓝 0) ∧
        (∀ᵐ z ∂volume.restrict (Ω : Set Plane), C z ∈ chartProjectionFiber g p z) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  classical
  intro u lam hu hlam hcrit v hvm hv B Hbound hB herr hprojectionError
  obtain ⟨a, σ, hσ, ha⟩ := exists_subseq_tendsto_tracefreeH1Mass_of_bounded g B hB
  refine ⟨σ, hσ, a, ha, ?_⟩
  intro p χ hs Ω hcompact htarget hplateau V A C
  have hΩ : (Ω : Set Plane) ⊆ (extChartAt model p).target :=
    subset_closure.trans htarget
  have hfinite : volume (Ω : Set Plane) < ⊤ :=
    (measure_mono subset_closure).trans_lt hcompact.measure_lt_top
  let _finitePatch : IsFiniteMeasure (volume.restrict (Ω : Set Plane)) := ⟨by
    simpa only [Measure.restrict_apply_univ] using hfinite⟩
  let μ := volume.restrict (Ω : Set Plane)
  obtain ⟨K, hK, hweak⟩ := chart_weak_limit g p χ hs (fun n ↦ B (σ n))
    (fun n ↦ hB (σ n)) ha
  refine ⟨K, hK, hweak, ?_⟩
  have hraw : Tendsto (fun n ↦ eLpNorm
      (endomorphismCoordinate p (weightedAuxiliaryTensor (u (σ n)) (lam (σ n))) - A)
      (3 / 2) μ) atTop (𝓝 0) := by
    let L := tracefreeMassChart g p χ hs
    have hmass : Tendsto (fun n ↦ eLpNorm
        ((L (tracefreeH1Mass g (B (σ n))) : Plane → Plane →L[ℝ] Plane) - A)
        (3 / 2) μ) atTop (𝓝 0) :=
      tendsto_threeHalves_of_two
        (fun n ↦ ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)).restrict)
        (tendsto_restrict ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1
          ((L.continuous.tendsto a).comp ha)))
    have herror := (herr p χ hs Ω hcompact htarget hplateau).comp hσ.tendsto_atTop
    have hadd := herror.add hmass
    simp only [add_zero] at hadd
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hadd
      (fun _ ↦ bot_le)
    intro n
    have heq : endomorphismCoordinate p
        (weightedAuxiliaryTensor (u (σ n)) (lam (σ n))) - A =
        (endomorphismCoordinate p (weightedAuxiliaryTensor (u (σ n)) (lam (σ n))) -
          (L (tracefreeH1Mass g (B (σ n))) : Plane → Plane →L[ℝ] Plane)) +
        ((L (tracefreeH1Mass g (B (σ n))) : Plane → Plane →L[ℝ] Plane) - A) := by abel
    change eLpNorm (endomorphismCoordinate p (weightedAuxiliaryTensor (u (σ n)) (lam (σ n))) - A) (3 / 2) μ ≤ _
    rw [heq]
    exact eLpNorm_add_le (by
      rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]
      norm_num)
  let vj : ℕ → M → ℝ := fun n x ↦
    Real.log (energy (lam (σ n)) (u (σ n) x) (gradient (u (σ n)) x))
  let Vj : ℕ → Plane → ℝ := fun n ↦ chartScalarLocalization p (fun x ↦ χ x * vj n x)
  let Pj : ℕ → Plane → Plane →L[ℝ] Plane := fun n ↦
    endomorphismCoordinate p (auxiliaryTensor (u (σ n)) (lam (σ n)))
  let Qj : ℕ → Plane → Plane →L[ℝ] Plane := fun n ↦
    endomorphismCoordinate p (gradientProjection (u (σ n)))
  let Aj : ℕ → Plane → Plane →L[ℝ] Plane := fun n ↦
    endomorphismCoordinate p (weightedAuxiliaryTensor (u (σ n)) (lam (σ n)))
  let T : Plane →L[ℝ] Plane := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ Plane
  have hvjm (n : ℕ) : Measurable (vj n) :=
    Real.measurable_log.comp
      (energy_contMDiff (u (σ n)) (hu (σ n)).1 (lam (σ n))).continuous.measurable
  obtain ⟨L, _, hlocal, _⟩ := exists_surface_cutoff_localization_lp_bounds g p χ
    χ.contMDiff hs 3 (by norm_num) (by norm_num)
  have hVm : AEStronglyMeasurable V μ := (hlocal v hvm).1.aestronglyMeasurable.restrict
  have hVjm (n : ℕ) : AEStronglyMeasurable (Vj n) μ :=
    (hlocal (vj n) (hvjm n)).1.aestronglyMeasurable.restrict
  have hVj : Tendsto (fun n ↦ eLpNorm (Vj n - V) 3 μ) atTop (𝓝 0) := by
    apply tendsto_restrict
    have hlim := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal L)
      (hv.comp hσ.tendsto_atTop) (Or.inr ENNReal.ofReal_ne_top)
    simp only [mul_zero] at hlim
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ bot_le)
    intro n
    have heq : Vj n - V = chartScalarLocalization p (fun x ↦ χ x * (vj n x - v x)) := by
      rw [← scalar_sub]
      congr 1
      funext x
      exact (mul_sub _ _ _).symm
    change eLpNorm (Vj n - V) 3 volume ≤ _
    rw [heq]
    exact (hlocal (vj n - v) ((hvjm n).sub hvm)).2
  have hplateauV (n : ℕ) (z : Plane) (hz : z ∈ Ω) :
      Vj n z = vj n ((extChartAt model p).symm z) := by
    simp only [Vj, scalar_on_target p _ (hΩ hz), hplateau z hz, one_mul]
  have hAj (n : ℕ) (z : Plane) (hz : z ∈ Ω) :
      Aj n z = auxiliaryTensorWeight (Vj n z) • (Pj n z - T) := by
    rw [hplateauV n z hz]
    exact coordinate_weighted g p (u (σ n)) (lam (σ n)) (hΩ hz)
  have hAm : AEStronglyMeasurable A μ := (Lp.aestronglyMeasurable _).restrict
  have hAjm (n : ℕ) : AEStronglyMeasurable (Aj n) μ := by
    have hAm := (sectionChartMeasurable_auxiliary_fields_of_finite_criticalSet
      (u (σ n)) (lam (σ n)) (hu (σ n)).1 (hlam (σ n)) (hcrit (σ n))).1
    apply (measurable_localized_endomorphismCoordinate p χ χ.contMDiff.continuous
      (weightedAuxiliaryTensor (u (σ n)) (lam (σ n))) hAm).aestronglyMeasurable.restrict.congr
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with z hzΩ
    rw [scalar_on_target p _ (hΩ hzΩ), hplateau z hzΩ, one_smul]
  obtain ⟨hEm, hE⟩ := hprojectionError p χ hs
  let E : ℕ → Plane → Plane →L[ℝ] Plane := fun n z ↦
    auxiliaryTensorWeight (Vj n z) • (Pj n z - Qj n z)
  have hEco (n : ℕ) :
      (fun z ↦ chartScalarLocalization p (χ : M → ℝ) z •
        endomorphismCoordinate p (fun x ↦
          auxiliaryTensorWeight (vj n x) •
            (auxiliaryTensor (u (σ n)) (lam (σ n)) x - gradientProjection (u (σ n)) x)) z)
        =ᵐ[μ] E n := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with z hz
    rw [scalar_on_target p _ (hΩ hz), hplateau z hz, one_smul]
    dsimp only [E]
    rw [hplateauV n z hz]
    exact coordinate_difference g p (u (σ n)) (lam (σ n)) z
  have hEjm (n : ℕ) : AEStronglyMeasurable (E n) μ :=
    (hEm (σ n)).restrict.congr (hEco n)
  have hEj : Tendsto (fun n ↦ eLpNorm (E n) (3 / 2) μ) atTop (𝓝 0) := by
    have ht := tendsto_restrict (s := (Ω : Set Plane)) (hE.comp hσ.tendsto_atTop)
    exact ht.congr (fun n ↦ eLpNorm_congr_ae (hEco n))
  have hQm (n : ℕ) : AEStronglyMeasurable (Qj n) μ := by
    apply (((aestronglyMeasurable_const.add ((hVjm n).pow 2)).smul
      ((hAjm n).sub (hEjm n))).add_const T).congr
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with z hz
    change (1 + Vj n z ^ 2) • (Aj n z - E n z) + T = Qj n z
    rw [hAj n z hz]
    dsimp only [E, auxiliaryTensorWeight]
    rw [← smul_sub, smul_smul, mul_inv_cancel₀ (ne_of_gt (by positivity)), one_smul]
    abel
  have hAweighted : Tendsto (fun n ↦ eLpNorm
      ((fun z ↦ auxiliaryTensorWeight (Vj n z) • (Pj n z - T)) - A)
      (3 / 2) μ) atTop (𝓝 0) := by
    apply hraw.congr
    intro n
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with z hz
    exact congrArg (fun W ↦ W - A z) (hAj n z hz)
  obtain ⟨U, W, hU, hW, hframe⟩ := exists_chart_frame_opNorm_bounds g p
    (closure (Ω : Set Plane)) hcompact htarget
  have hQin (n : ℕ) : ∀ᵐ z ∂μ, Qj n z ∈ chartProjectionFiber g p z := by
    filter_upwards [ae_noncritical g p (u (σ n)) (Ω : Set Plane) Ω.isOpen.measurableSet
      hΩ (hcrit (σ n)),
      ae_restrict_mem Ω.isOpen.measurableSet] with z hn hz
    exact (chartProjectionFiber_closed_and_gradientProjection_mem g p (hΩ hz)).2.2 _ hn
  have hQbound (n : ℕ) : ∀ᵐ z ∂μ, ‖Qj n z‖ ≤ W * U := by
    filter_upwards [hQin n, ae_restrict_mem Ω.isOpen.measurableSet] with z hq hz
    exact ((chartProjectionFiber_closed_and_gradientProjection_mem g p (hΩ hz)).2.1 _ hq).trans
      (mul_le_mul (hframe z (subset_closure hz)).2 (hframe z (subset_closure hz)).1
        (ContinuousLinearMap.opNorm_nonneg _) hW)
  let S : Plane → Set (Plane →L[ℝ] Plane) := fun z ↦
    if z ∈ (extChartAt model p).target then chartProjectionFiber g p z else univ
  have hS (z : Plane) : IsClosed (S z) := by
    dsimp only [S]
    split_ifs with hz
    · exact (chartProjectionFiber_closed_and_gradientProjection_mem g p hz).1
    · exact isClosed_univ
  have hQS (n : ℕ) : ∀ᵐ z ∂μ, Qj n z ∈ S z := by
    filter_upwards [hQin n, ae_restrict_mem Ω.isOpen.measurableSet] with z hq hz
    simpa only [S, hΩ hz, ↓reduceIte] using hq
  obtain ⟨_, hC, _, hCS, _, hQlim⟩ := strong_L3_limit_of_weighted_approximation
    Vj V Pj Qj A T hVm hAm hQm hVj hAweighted hEj (mul_nonneg hW hU) hQbound S hS hQS
  refine ⟨hC, hraw, hQlim, ?_⟩
  filter_upwards [hCS, ae_restrict_mem Ω.isOpen.measurableSet] with z hz hzΩ
  simpa only [S, hΩ hzΩ, ↓reduceIte] using hz


/-- A finite-critical sequence with a genuine uniform Lorentzian estimate has
one native projection limit compatible with its given strong scalar limit. -/
theorem exists_finite_critical_projection_limit_of_lorentzian_bound
    (g : SmoothMetric M) (D : ℝ) (hD : 0 ≤ D) :
  letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  ∀ (u : ℕ → M → ℝ) (lam : ℕ → ℝ),
    Tendsto lam atTop atTop →
    (∀ n, IsEigenfunction (u n) (lam n)) → (∀ n, 1 ≤ lam n) →
    (∀ n, (criticalSet (u n)).Finite) →
    (∀ n, Integrable (fun x ↦ weightedLogEnergyGradient (u n) (lam n) x ^ 2 /
      (1 + Real.log (energy (lam n) (u n x) (gradient (u n) x)) ^ 2))
      (riemannianVolume g)) →
    (∀ n, (∫ x, weightedLogEnergyGradient (u n) (lam n) x ^ 2 /
      (1 + Real.log (energy (lam n) (u n x) (gradient (u n) x)) ^ 2)
      ∂riemannianVolume g) ≤ D) →
  ∀ (v : M → ℝ), Measurable v →
    Tendsto (fun n ↦ eLpNorm
      ((fun x ↦ Real.log (energy (lam n) (u n x) (gradient (u n) x))) - v)
      3 (riemannianVolume g)) atTop (𝓝 0) →
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ a : TracefreeCompletion g .mass,
      ∀ (p : M) (χ : C^∞⟮model, M; ℝ⟯)
        (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
        (Ω : TopologicalSpace.Opens Plane),
        IsCompact (closure (Ω : Set Plane)) →
        closure (Ω : Set Plane) ⊆ (extChartAt model p).target →
        (∀ z ∈ Ω, χ ((extChartAt model p).symm z) = 1) →
      let V := chartScalarLocalization p (fun x ↦ χ x * v x)
      let A : Plane → Plane →L[ℝ] Plane := tracefreeMassChart g p χ hs a
      let C : Plane → Plane →L[ℝ] Plane := fun z ↦
        (1 + V z ^ 2) • A z + (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ Plane
      ∃ K : Plane → Plane →L[ℝ] Plane →L[ℝ] Plane,
        MemLp K 2 volume ∧
        (∀ (ell : (Plane →L[ℝ] Plane) →L[ℝ] ℝ) (d : Plane)
          (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤),
          (∫ z, ell (A z) * fderiv ℝ (ψ : Plane → ℝ) z d) =
            -(∫ z, ell (K z d) * ψ z)) ∧
        MemLp C 3 (volume.restrict (Ω : Set Plane)) ∧
        Tendsto (fun n ↦ eLpNorm
          (endomorphismCoordinate p (weightedAuxiliaryTensor (u (σ n)) (lam (σ n))) - A)
          (3 / 2) (volume.restrict (Ω : Set Plane))) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ eLpNorm
          (endomorphismCoordinate p (gradientProjection (u (σ n))) - C)
          3 (volume.restrict (Ω : Set Plane))) atTop (𝓝 0) ∧
        (∀ᵐ z ∂volume.restrict (Ω : Set Plane), C z ∈ chartProjectionFiber g p z) := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro u lam ht hu hlam hcrit hL hLD v hvm hv
  have hpos (n : ℕ) : 0 < lam n := zero_lt_one.trans_le (hlam n)
  obtain ⟨B, H, _hH, hB, herr⟩ := exists_finite_critical_tensor_correction_sequence
    g D hD u lam ht hu hlam hcrit hL hLD
  have hprojectionError (p : M) (χ : C^∞⟮model, M; ℝ⟯)
      (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source) :=
    tendsto_localized_weighted_projection_difference_eLpNorm_of_lorentzian_bound
      g D hD p χ χ.contMDiff hs u lam hu hpos hcrit hL hLD ht
  obtain ⟨σ, hσ, a, _ha, hlocal⟩ := exists_finite_critical_projection_limit_of_correction
    g u lam hu hpos hcrit v hvm hv B H hB herr hprojectionError
  exact ⟨σ, hσ, a, hlocal⟩

end CriticalPoint
