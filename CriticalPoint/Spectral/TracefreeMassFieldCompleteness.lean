module

public import CriticalPoint.Spectral.TracefreeFieldData
import CriticalPoint.Analysis.TracefreePairingRegularity
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Analysis.Normed.Group.Completeness
import Mathlib.Tactic

/-!
# Intrinsic L2 limits of native mass-Cauchy smooth tensors

On the original compact Hausdorff smooth Borel surface with a fixed smooth
metric, every sequence of smooth symmetric tracefree tangent endomorphisms whose
native mass images are Cauchy has an actual chart-measurable tangent Hom field
limit. Its intrinsic Hilbert--Schmidt norm and every approximation error belong
to L2 for the original Riemannian volume. The whole sequence converges in that
intrinsic L2 norm, and a strictly increasing subsequence converges almost
everywhere in the actual tangent Hom fibers.

Choose a subsequence whose successive native mass distances are summable.
The exact smooth scalar energy norm identity and Mathlib's almost-everywhere
summability theorem give summable intrinsic increments. Hilbert--Schmidt norm
dominates operator norm, so completeness of the actual fibers gives their
limits. Choose a Borel set of full measure where these limits exist and set the
field to zero elsewhere. In every genuine Hom chart its coordinates are
pointwise limits of measurable cutoff coordinates of the smooth sequence.
This uses no measurability of an arbitrarily chosen orthonormal frame.

Fatou's lemma applied to scalar intrinsic norms bounds the limit's L2 norm by
the native completion norm. Applied to each smooth difference sequence, it
bounds every intrinsic approximation error by the corresponding native error;
convergence in the native completion therefore gives strong intrinsic L2
convergence. All fiber norms use the exact metric instance.

This is the measurable tensor completeness step behind Gu--Yau,
`critical-points.pdf`, Theorem 3.6, pp. 10--12. It assumes no PDE, smooth local
representative, or completed-field realization. The separate mass-realization
assembly uses this result to obtain its exact pairing and chart identities.
-/

public section
open Bundle MeasureTheory Set Filter
open scoped Manifold ContDiff Topology ENNReal Classical
noncomputable section
namespace CriticalPoint

local instance massCompletenessEndNormed : NormedAddCommGroup (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance massCompletenessEndSpace : NormedSpace ℝ (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedSpace

private lemma hs_apply_le {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (b : OrthonormalBasis (Fin 2) ℝ E) (A : E →L[ℝ] F) (v : E) :
    ‖A v‖ ^ 2 ≤ (∑ i, ‖A (b i)‖ ^ 2) * ‖v‖ ^ 2 := by
  have hrepr : v = ∑ i, inner ℝ (b i) v • b i := (b.sum_repr' v).symm
  have hinner (w : F) : inner ℝ (A v) w ^ 2 ≤
      (∑ i, inner ℝ (A (b i)) w ^ 2) * ‖v‖ ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i ↦ inner ℝ (A (b i)) w) (fun i ↦ inner ℝ (b i) v)
    rw [b.sum_sq_inner_right v] at h
    have heq : inner ℝ (A v) w = ∑ i, inner ℝ (A (b i)) w * inner ℝ (b i) v := by
      calc
        _ = inner ℝ (A (∑ i, inner ℝ (b i) v • b i)) w := congrArg (fun z ↦ inner ℝ (A z) w) hrepr
        _ = _ := by
          rw [map_sum, sum_inner]
          apply Finset.sum_congr rfl
          intro i _
          rw [map_smul, real_inner_smul_left, mul_comm]
    rwa [heq]
  have h := hinner (A v)
  have hbound : (∑ i, inner ℝ (A (b i)) (A v) ^ 2) ≤
      (∑ i, ‖A (b i)‖ ^ 2) * ‖A v‖ ^ 2 := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    have h := norm_inner_le_norm (𝕜 := ℝ) (A (b i)) (A v)
    have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h
    simpa only [Real.norm_eq_abs, sq_abs, mul_pow] using hs
  rw [real_inner_self_eq_norm_sq] at h
  by_cases hv : ‖A v‖ = 0
  · simpa only [hv, zero_pow (by decide : 2 ≠ 0)] using
      mul_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg ‖A (b i)‖) (sq_nonneg ‖v‖)
  · have hp := sq_pos_of_ne_zero hv
    nlinarith [mul_le_mul_of_nonneg_right hbound (sq_nonneg ‖v‖)]

private lemma hs_opNorm_le {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (b : OrthonormalBasis (Fin 2) ℝ E) (A : E →L[ℝ] F) :
    ‖A‖ ≤ Real.sqrt (∑ i, ‖A (b i)‖ ^ 2) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro v
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
  exact hs_apply_le b A v

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M]

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private lemma smooth_mass_norm_eq (g : SmoothMetric M) (U : TracefreeSmooth g) :
    tracefreeFieldMassNorm g U.1 =
      fun x ↦ Real.sqrt (tracefreeIntegrand g .mass U U x) := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  funext x
  simp only [tracefreeFieldMassNorm, tracefreeIntegrand, tracefreeMassIntegrand,
    real_inner_self_eq_norm_sq]

private lemma smooth_mass_memLp (g : SmoothMetric M) (U : TracefreeSmooth g) :
    MemLp (tracefreeFieldMassNorm g U.1) 2 (riemannianVolume g) := by
  rw [smooth_mass_norm_eq]
  exact tracefreeIntegrand_sqrt_memLp g .mass U

private lemma smooth_mass_eLpNorm (g : SmoothMetric M) (U : TracefreeSmooth g) :
    eLpNorm (tracefreeFieldMassNorm g U.1) 2 (riemannianVolume g) =
      ENNReal.ofReal ‖tracefreeSmoothToCompletion g .mass U‖ := by
  rw [smooth_mass_norm_eq, eLpNorm_sqrt_tracefreeIntegrand]
  congr 1
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [tracefreeSmoothPart_norm_sq, ← real_inner_self_eq_norm_sq,
    tracefreeSmoothToCompletion_inner]
  rfl

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private lemma mass_norm_tendsto (g : SmoothMetric M)
    (A : ℕ → ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (T : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x) (x : M)
    (h : Tendsto (fun n ↦ A n x) atTop (𝓝 (T x))) :
    Tendsto (fun n ↦ tracefreeFieldMassNorm g (A n) x) atTop
      (𝓝 (tracefreeFieldMassNorm g T x)) := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  apply Real.continuous_sqrt.continuousAt.tendsto.comp
  apply tendsto_finsetSum
  intro i _
  exact ((continuous_id.clm_apply (continuous_const (y := tracefreeBasis g x i))).continuousAt.tendsto.comp h).norm.pow 2

private lemma exists_ae_fiber_limit (g : SmoothMetric M) (U : ℕ → TracefreeSmooth g)
    (hU : CauchySeq (fun n ↦ tracefreeSmoothToCompletion g .mass (U n))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ x ∂riemannianVolume g, ∃ T : TangentSpace model x →L[ℝ] TangentSpace model x,
        Tendsto (fun n ↦ (U (φ n)).1 x) atTop (𝓝 T) := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨φ, hφ, hs⟩ := Metric.exists_subseq_summable_dist_of_cauchySeq _ hU
  refine ⟨φ, hφ, ?_⟩
  have hn : ∑' n, eLpNorm
      (tracefreeFieldMassNorm g (U (φ (n + 1)) - U (φ n)).1) 2 (riemannianVolume g) ≠ ⊤ := by
    simp_rw [smooth_mass_eLpNorm, map_sub, ← dist_eq_norm]
    exact hs.tsum_ofReal_ne_top
  have hae := summable_norm_of_tsum_eLpNorm_ne_top (by norm_num : (1 : ℝ≥0∞) ≤ 2) hn
  filter_upwards [hae] with x hx
  have : CompleteSpace (TangentSpace model x) :=
    VectorBundle.completeSpace ℝ Plane (TangentSpace model : M → Type _) x
  let _homNormed : NormedAddCommGroup (TangentSpace model x →L[ℝ] TangentSpace model x) :=
    ContinuousLinearMap.toNormedAddCommGroup
  apply cauchySeq_tendsto_of_complete
  apply cauchySeq_of_summable_dist
  apply Summable.of_nonneg_of_le (fun _ ↦ dist_nonneg) _ hx
  intro n
  rw [dist_comm, dist_eq_norm]
  apply (hs_opNorm_le (tracefreeBasis g x) _).trans_eq
  simp only [tracefreeFieldMassNorm, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  rfl

private lemma exists_chart_measurable_limit (g : SmoothMetric M)
    (U : ℕ → TracefreeSmooth g)
    (hU : ∀ᵐ x ∂riemannianVolume g, ∃ T : TangentSpace model x →L[ℝ] TangentSpace model x,
      Tendsto (fun n ↦ (U n).1 x) atTop (𝓝 T)) :
    ∃ T : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x,
      SectionChartMeasurable (F := Plane →L[ℝ] Plane) T ∧
        ∀ᵐ x ∂riemannianVolume g, Tendsto (fun n ↦ (U n).1 x) atTop (𝓝 (T x)) := by
  obtain ⟨s, hsae, hsm, hs⟩ := hU.exists_measurable_mem
  let T : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x :=
    fun x ↦ if hx : x ∈ s then (hs x hx).choose else 0
  have hT (x : M) (hx : x ∈ s) :
      Tendsto (fun n ↦ (U n).1 x) atTop (𝓝 (T x)) := by
    simpa only [T, dite_eq_left hx] using (hs x hx).choose_spec
  refine ⟨T, ?_, (show ∀ᵐ x ∂riemannianVolume g, x ∈ s from hsae).mono hT⟩
  intro p
  let e := trivializationAt (Plane →L[ℝ] Plane)
    (fun x : M ↦ TangentSpace model x →L[ℝ] TangentSpace model x) p
  let c : ℕ → e.baseSet → (Plane →L[ℝ] Plane) := fun n x ↦
    if x.1 ∈ s then (e (TotalSpace.mk' (Plane →L[ℝ] Plane) x.1 ((U n).1 x.1))).2 else 0
  have hc (n : ℕ) : Measurable (c n) := by
    apply Measurable.ite (hsm.preimage measurable_subtype_coe) _ measurable_const
    exact ((e.continuousOn.comp_continuous
      ((U n).1.contMDiff.continuous.comp continuous_subtype_val)
      (fun x ↦ e.mem_source.mpr x.2)).snd).measurable
  apply measurable_of_tendsto_metrizable' atTop hc
  apply tendsto_pi_nhds.mpr
  intro x
  have he : ∀ A : TangentSpace model x.1 →L[ℝ] TangentSpace model x.1,
      (e (TotalSpace.mk' (Plane →L[ℝ] Plane) x.1 A)).2 =
        e.continuousLinearMapAt ℝ x.1 A := fun A ↦
    (Trivialization.continuousLinearMapAt_apply_of_mem ℝ e x.2 A).symm
  change Tendsto (fun n ↦ c n x) atTop
    (𝓝 ((e (TotalSpace.mk' (Plane →L[ℝ] Plane) x.1 (T x.1))).2))
  by_cases hx : x.1 ∈ s
  · simp only [c, ite_eq_left hx, he]
    convert (e.continuousLinearMapAt ℝ x.1).continuous.continuousAt.tendsto.comp
      (hT x.1 hx) using 1
    funext n
    rfl
  · simp only [c, ite_eq_right hx, T, dite_eq_right hx, he, map_zero]
    exact tendsto_const_nhds

private lemma mass_limit_bound (g : SmoothMetric M) (U : ℕ → TracefreeSmooth g)
    (z : TracefreeCompletion g .mass)
    (hz : Tendsto (fun n ↦ tracefreeSmoothToCompletion g .mass (U n)) atTop (𝓝 z))
    (T : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (hT : ∀ᵐ x ∂riemannianVolume g, Tendsto (fun n ↦ (U n).1 x) atTop (𝓝 (T x))) :
    MemLp (tracefreeFieldMassNorm g T) 2 (riemannianVolume g) ∧
      eLpNorm (tracefreeFieldMassNorm g T) 2 (riemannianVolume g) ≤ ENNReal.ofReal ‖z‖ := by
  have hnorm : ∀ᵐ x ∂riemannianVolume g,
      Tendsto (fun n ↦ tracefreeFieldMassNorm g (U n).1 x) atTop
        (𝓝 (tracefreeFieldMassNorm g T x)) :=
    hT.mono fun x hx ↦ mass_norm_tendsto g (fun n ↦ (U n).1) T x hx
  have hm (n : ℕ) := (smooth_mass_memLp g (U n)).aestronglyMeasurable
  have hTm := aestronglyMeasurable_of_tendsto_ae atTop hm hnorm
  have hb := Lp.eLpNorm_lim_le_liminf_eLpNorm hm _ hTm hnorm (p := 2)
  have hln : Tendsto (fun n ↦ eLpNorm (tracefreeFieldMassNorm g (U n).1) 2
      (riemannianVolume g)) atTop (𝓝 (ENNReal.ofReal ‖z‖)) := by
    simp_rw [smooth_mass_eLpNorm]
    exact ENNReal.tendsto_ofReal hz.norm
  rw [hln.liminf_eq] at hb
  exact ⟨hb.trans_lt ENNReal.ofReal_lt_top, hb⟩

/-- Every native mass-Cauchy smooth tensor sequence has a chart-measurable
intrinsic L2 limit and a subsequence converging almost everywhere in its actual fibers. -/
theorem exists_tracefree_mass_cauchy_limit (g : SmoothMetric M)
    (U : ℕ → TracefreeSmooth g)
    (hU : CauchySeq (fun n ↦ tracefreeSmoothToCompletion g .mass (U n))) :
    ∃ T : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x,
      SectionChartMeasurable (F := Plane →L[ℝ] Plane) T ∧
      MemLp (tracefreeFieldMassNorm g T) 2 (riemannianVolume g) ∧
      (∀ n, MemLp (tracefreeFieldMassNorm g (fun x ↦ (U n).1 x - T x)) 2
        (riemannianVolume g)) ∧
      Tendsto (fun n ↦ eLpNorm (tracefreeFieldMassNorm g (fun x ↦ (U n).1 x - T x))
        2 (riemannianVolume g)) atTop (𝓝 0) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ᵐ x ∂riemannianVolume g, Tendsto (fun n ↦ (U (φ n)).1 x) atTop (𝓝 (T x)) := by
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hU
  obtain ⟨φ, hφ, hφae⟩ := exists_ae_fiber_limit g U hU
  obtain ⟨T, hTm, hT⟩ := exists_chart_measurable_limit g (fun n ↦ U (φ n)) hφae
  have hzφ := hz.comp hφ.tendsto_atTop
  have hL := mass_limit_bound g (fun n ↦ U (φ n)) z hzφ T hT
  have he (n : ℕ) := mass_limit_bound g (fun m ↦ U n - U (φ m))
    (tracefreeSmoothToCompletion g .mass (U n) - z)
    (by simpa only [map_sub, Function.comp_apply] using tendsto_const_nhds.sub hzφ)
    (fun x ↦ (U n).1 x - T x)
    (hT.mono fun x hx ↦ tendsto_const_nhds.sub hx)
  refine ⟨T, hTm, hL.1, fun n ↦ (he n).1, ?_, φ, hφ, hT⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _
    (fun _ ↦ zero_le) (fun n ↦ (he n).2)
  simpa only [sub_self, norm_zero, ENNReal.ofReal_zero] using
    ENNReal.tendsto_ofReal (hz.sub (tendsto_const_nhds (x := z))).norm

end CriticalPoint
