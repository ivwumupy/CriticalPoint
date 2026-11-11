module

public import CriticalPoint.Spectral.TracefreeFieldData
public import CriticalPoint.Geometry.RiemannianVolumeFinite
import CriticalPoint.Geometry.TracefreeLocalFrame
import CriticalPoint.Geometry.TracefreeSupportedExtension
import CriticalPoint.Geometry.ChartPartitionOfUnity
import CriticalPoint.Analysis.TracefreePairingRegularity
import CriticalPoint.Spectral.TracefreeMassCutoff
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.Tactic

/-!
# Smooth tracefree tensor density in every finite Lq space

On the original compact Hausdorff smooth Borel surface, every chart-measurable
actual tangent endomorphism with intrinsic Hilbert--Schmidt norm in Lq, for any
real q ≥ 1, and which is metric-self-adjoint and trace-zero almost everywhere,
has a genuine `TracefreeSmooth g` approximation with arbitrarily small intrinsic
Lq error. The metric instance is literally `⟨g.toRiemannianMetric⟩`, and all
integrals and Lq norms use `riemannianVolume g`. The empty surface is included.

Choose the native finite smooth chart partition. On each chart use the actual
two-element Hilbert--Schmidt orthonormal tracefree frame, and extend its product
with the partition cutoff χ to global smooth tracefree fields W. The scalar
coefficient χ⁻¹ ⟨X,W⟩ is measurable and bounded in absolute value by |X|; at
cutoff zeros it is zero, and elsewhere the cutoff cancels exactly. The frame
identity reconstructs χX almost everywhere from these coefficients and W.
Continuous-map Lq density followed by native manifold smooth approximation
approximates the coefficients by smooth functions. Compactness bounds |W|, so
scalar Lq errors control the reconstructed tensor errors. The finite partition
identity and the Lq triangle inequality finish with tolerance ε/(n+1).

Pairing measurability is proved in the actual Hom trivializations using the
basis-independent trace of composition. A finite chart cover globalizes it.
Polarization expresses the error norm through the given measurable |X| and
pairings with a smooth tensor. A pointwise Hilbert--Schmidt embedding supplies
the norm and triangle identities; no measurability of the chosen orthonormal
basis, global frame, mass realization, or tensor density premise is required.

Source: Gu--Yau, `critical-points.pdf`, Theorem 3.6, p. 12, the density step in
the dual estimate. This module supplies that density for every finite q ≥ 1;
the duality estimate is assembled separately. The scalar approximation pattern
is the same as in `Analysis.SurfaceTangentLpDensity`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
public section
open Bundle MeasureTheory Filter Set
open scoped Manifold ContDiff Topology ENNReal
noncomputable section
namespace CriticalPoint

local instance tracefreeLpDensityEndNormed : NormedAddCommGroup (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance tracefreeLpDensityEndSpace : NormedSpace ℝ (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedSpace

section GenericMeasurability
variable {B F : Type*} {E : B → Type*}
  [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B] [CompactSpace B]
  [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  [∀ x, Nonempty (E x)]

omit [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] [∀ x, Nonempty (E x)] in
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

end GenericMeasurability

section ActualPairings
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]

private def modelTrace : (Plane →L[ℝ] Plane) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ LinearMap.trace ℝ Plane A.toLinearMap
      map_add' := fun A B ↦ (LinearMap.trace ℝ Plane).map_add A.toLinearMap B.toLinearMap
      map_smul' := fun a A ↦ (LinearMap.trace ℝ Plane).map_smul a A.toLinearMap }

private lemma measurable_trace_comp
    (g : SmoothMetric M)
    (A : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (hA : SectionChartMeasurable (F := Plane →L[ℝ] Plane) A)
    (V : TracefreeSmooth g) :
    Measurable (fun x ↦ LinearMap.trace ℝ (TangentSpace model x)
      ((V.1 x).comp (A x)).toLinearMap) := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  apply measurable_of_finite_chart_restrictions
    (F := Plane →L[ℝ] Plane)
    (E := fun x : M ↦ TangentSpace model x →L[ℝ] TangentSpace model x)
  intro p
  let e := trivializationAt (Plane →L[ℝ] Plane)
    (fun x : M ↦ TangentSpace model x →L[ℝ] TangentSpace model x) p
  let t := trivializationAt Plane (TangentSpace model : M → Type _) p
  have hVc : Continuous (fun x : e.baseSet ↦ (e (TotalSpace.mk' (Plane →L[ℝ] Plane) x.1 (V.1 x.1))).2) :=
    (e.continuousOn.comp_continuous (V.1.contMDiff.continuous.comp continuous_subtype_val)
      (fun x ↦ e.mem_source.mpr x.2)).snd
  have hcomp : Measurable (fun x : e.baseSet ↦
      (e (TotalSpace.mk' (Plane →L[ℝ] Plane) x.1 (V.1 x.1))).2.comp
        (e (TotalSpace.mk' (Plane →L[ℝ] Plane) x.1 (A x.1))).2) :=
    ((continuous_fst.clm_comp continuous_snd).measurable.comp (hVc.measurable.prodMk (hA p)))
  have hm := modelTrace.continuous.measurable.comp hcomp
  convert hm using 1
  funext x
  have hx : x.1 ∈ t.baseSet := x.2.1
  change LinearMap.trace ℝ (TangentSpace model x.1) ((V.1 x.1).comp (A x.1)).toLinearMap =
    LinearMap.trace ℝ Plane
      ((ContinuousLinearMap.inCoordinates Plane (TangentSpace model : M → Type _)
        Plane (TangentSpace model : M → Type _) p x.1 p x.1 (V.1 x.1)).comp
      (ContinuousLinearMap.inCoordinates Plane (TangentSpace model : M → Type _)
        Plane (TangentSpace model : M → Type _) p x.1 p x.1 (A x.1))).toLinearMap
  rw [ContinuousLinearMap.inCoordinates_eq hx hx, ContinuousLinearMap.inCoordinates_eq hx hx]
  have hcancel := (t.continuousLinearEquivAt ℝ x.1 hx).symm_apply_apply
  have heq :
      ((t.continuousLinearEquivAt ℝ x.1 hx).toContinuousLinearMap.comp
        ((V.1 x.1).comp (t.continuousLinearEquivAt ℝ x.1 hx).symm.toContinuousLinearMap)).comp
      ((t.continuousLinearEquivAt ℝ x.1 hx).toContinuousLinearMap.comp
        ((A x.1).comp (t.continuousLinearEquivAt ℝ x.1 hx).symm.toContinuousLinearMap)) =
      (t.continuousLinearEquivAt ℝ x.1 hx).toContinuousLinearMap.comp
        (((V.1 x.1).comp (A x.1)).comp (t.continuousLinearEquivAt ℝ x.1 hx).symm.toContinuousLinearMap) := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hcancel]
  rw [heq]
  simpa only [LinearEquiv.conj_apply, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.comp_assoc, ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap,
    ContinuousLinearEquiv.toLinearEquiv_symm] using
    (LinearMap.trace_conj' ((V.1 x.1).comp (A x.1)).toLinearMap
      (t.continuousLinearEquivAt ℝ x.1 hx).toLinearEquiv).symm

end ActualPairings

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M]

private theorem scalar_approx (g : SmoothMetric M) (q : ℝ) (hq : 1 ≤ q)
    (f : M → ℝ) (hf : MemLp f (ENNReal.ofReal q) (riemannianVolume g))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u : C^∞⟮model, M; 𝓘(ℝ, ℝ), ℝ⟯,
      eLpNorm (f - (u : M → ℝ)) (ENNReal.ofReal q) (riemannianVolume g) < ENNReal.ofReal ε := by
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact Plane M
  let : Fact (1 ≤ ENNReal.ofReal q) := ⟨by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq⟩
  have hs : DenseRange (fun u : C^∞⟮model, M; 𝓘(ℝ, ℝ), ℝ⟯ ↦ (u : C(M, ℝ))) := by
    rw [Metric.denseRange_iff]
    intro f δ hδ
    obtain ⟨u, hu, -⟩ := f.continuous.exists_contMDiff_approx model (⊤ : ℕ∞)
      (ε := fun _ ↦ δ) continuous_const (fun _ ↦ hδ)
    refine ⟨u, (ContinuousMap.dist_lt_iff hδ).mpr ?_⟩
    intro x
    simpa only [ContinuousMap.coe_apply, dist_comm] using hu x
  have hdC : DenseRange
      (ContinuousMap.toLp (ENNReal.ofReal q) (riemannianVolume g) ℝ : C(M, ℝ) →L[ℝ]
        Lp ℝ (ENNReal.ofReal q) (riemannianVolume g)) :=
    ContinuousMap.toLp_denseRange ℝ (riemannianVolume g) ℝ ENNReal.ofReal_ne_top
  have hd : DenseRange (fun u : C^∞⟮model, M; 𝓘(ℝ, ℝ), ℝ⟯ ↦
      ContinuousMap.toLp (ENNReal.ofReal q) (riemannianVolume g) ℝ (u : C(M, ℝ))) :=
    hdC.comp hs (ContinuousMap.toLp (ENNReal.ofReal q) (riemannianVolume g) ℝ).continuous
  obtain ⟨u, hu⟩ := hd.exists_dist_lt (hf.toLp f) hε
  let hum : MemLp u (ENNReal.ofReal q) (riemannianVolume g) :=
    (u : C(M, ℝ)).memLp (riemannianVolume g) ℝ
  have heq : hum.toLp u = ContinuousMap.toLp (ENNReal.ofReal q) (riemannianVolume g) ℝ
      (u : C(M, ℝ)) := by
    apply Lp.ext
    exact hum.coeFn_toLp.trans ((u : C(M, ℝ)).coeFn_toLp (riemannianVolume g)).symm
  have hdist : dist (hf.toLp f) (hum.toLp u) < ε := by rwa [heq]
  rw [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp] at hdist
  refine ⟨u, ?_⟩
  rw [← ENNReal.ofReal_toReal (hf.sub hum).eLpNorm_ne_top]
  exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr hdist

private def hsEmbedding (g : SmoothMetric M) (x : M) :
    (TangentSpace model x →L[ℝ] TangentSpace model x) →ₗ[ℝ]
      PiLp 2 (fun _ : Fin 2 ↦ TangentSpace model x) where
  toFun A := WithLp.toLp 2 (fun i ↦ A (tracefreeBasis g x i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem hsEmbedding_norm (g : SmoothMetric M)
    (A : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x) (x : M) :
    let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ‖hsEmbedding g x (A x)‖ = tracefreeFieldMassNorm g A x := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  dsimp only
  rw [← Real.sqrt_sq (norm_nonneg (hsEmbedding g x (A x))), PiLp.norm_sq_eq_of_L2]
  rfl

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem mass_pair_bound (g : SmoothMetric M)
    (A : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (V : TracefreeSmooth g) (x : M) :
    ‖tracefreeFieldMassPair g A V x‖ ≤
      tracefreeFieldMassNorm g A x * tracefreeFieldMassNorm g V.1 x := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  change ‖inner ℝ (hsEmbedding g x (A x)) (hsEmbedding g x (V.1 x))‖ ≤ _
  simpa only [hsEmbedding_norm] using
    norm_inner_le_norm (𝕜 := ℝ) (hsEmbedding g x (A x)) (hsEmbedding g x (V.1 x))

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
private theorem smooth_norm_continuous (g : SmoothMetric M) (V : TracefreeSmooth g) :
    Continuous (tracefreeFieldMassNorm g V.1) := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  convert (tracefreeIntegrand_continuous g .mass V V).sqrt using 1
  funext x
  simp only [tracefreeFieldMassNorm, tracefreeIntegrand, tracefreeMassIntegrand,
    real_inner_self_eq_norm_sq]

omit [T2Space M] in
private theorem measurable_mass_pair (g : SmoothMetric M)
    (A : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (hA : SectionChartMeasurable (F := Plane →L[ℝ] Plane) A)
    (V : TracefreeSmooth g) : Measurable (tracefreeFieldMassPair g A V) := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have he : tracefreeFieldMassPair g A V = fun x ↦ LinearMap.trace ℝ (TangentSpace model x)
      ((V.1 x).comp (A x)).toLinearMap := by
    funext x
    rw [LinearMap.trace_eq_sum_inner _ (tracefreeBasis g x)]
    apply Finset.sum_congr rfl
    intro i _
    change inner ℝ (A x _) (V.1 x _) = inner ℝ _ (V.1 x (A x _))
    rw [← V.selfAdjoint g]
    exact real_inner_comm _ _
  rw [he]
  exact measurable_trace_comp g A hA V

private theorem measurable_error (g : SmoothMetric M)
    (X : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (hX : SectionChartMeasurable (F := Plane →L[ℝ] Plane) X)
    (hm : AEStronglyMeasurable (tracefreeFieldMassNorm g X) (riemannianVolume g))
    (V : TracefreeSmooth g) : AEStronglyMeasurable
      (tracefreeFieldMassNorm g (fun x ↦ X x - V.1 x)) (riemannianVolume g) := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hv := (smooth_norm_continuous g V).measurable.aestronglyMeasurable
    (μ := riemannianVolume g)
  have hp := (measurable_mass_pair g X hX V).aestronglyMeasurable
    (μ := riemannianVolume g)
  have he : tracefreeFieldMassNorm g (fun x ↦ X x - V.1 x) = fun x ↦
      Real.sqrt ((tracefreeFieldMassNorm g X x)^2 -
        2 * tracefreeFieldMassPair g X V x + (tracefreeFieldMassNorm g V.1 x)^2) := by
    funext x
    simp only [← hsEmbedding_norm, map_sub]
    change ‖hsEmbedding g x (X x) - hsEmbedding g x (V.1 x)‖ =
      Real.sqrt (‖hsEmbedding g x (X x)‖^2 -
        2 * inner ℝ (hsEmbedding g x (X x)) (hsEmbedding g x (V.1 x)) +
        ‖hsEmbedding g x (V.1 x)‖^2)
    rw [← norm_sub_sq_real, Real.sqrt_sq (norm_nonneg _)]
  rw [he]
  exact Real.continuous_sqrt.comp_aestronglyMeasurable
    ((hm.pow 2).sub (hp.const_mul 2) |>.add (hv.pow 2))

private theorem localized_approx (g : SmoothMetric M) (q : ℝ) (hq : 1 ≤ q)
    (p : M) (χ : M → ℝ) (hχ : ContMDiff model 𝓘(ℝ, ℝ) ∞ χ)
    (hs : tsupport χ ⊆ (extChartAt model p).source)
    (X : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (hX : SectionChartMeasurable (F := Plane →L[ℝ] Plane) X)
    (hXp : MemLp (tracefreeFieldMassNorm g X) (ENNReal.ofReal q) (riemannianVolume g)) :
    let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    (∀ᵐ x ∂riemannianVolume g,
      (∀ v w : TangentSpace model x, inner ℝ (X x v) w = inner ℝ v (X x w)) ∧
      LinearMap.trace ℝ (TangentSpace model x) (X x).toLinearMap = 0) →
    ∀ ε : ℝ, 0 < ε → ∃ (V : TracefreeSmooth g) (r : M → ℝ),
      (∀ x, 0 ≤ r x) ∧
      eLpNorm r (ENNReal.ofReal q) (riemannianVolume g) ≤ ENNReal.ofReal ε ∧
      ∀ᵐ x ∂riemannianVolume g,
        tracefreeFieldMassNorm g (fun x ↦ χ x • X x - V.1 x) x ≤ r x := by
  classical
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  dsimp only
  intro hSTF ε hε
  have hqE : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq
  let : Fact (1 ≤ ENNReal.ofReal q) := ⟨hqE⟩
  obtain ⟨T, hT, hframe⟩ := exists_tracefree_local_orthonormal_frame g p
  have hW (i : Fin 2) := exists_tracefreeSmooth_supported_extension g
    (extChartAt model p).source (isOpen_extChartAt_source p) ⟨χ, hχ⟩ hs (T i) (hT i)
    (fun x hx ↦ ⟨(hframe x hx).1 i, (hframe x hx).2.1 i⟩)
  choose W hW using hW
  change ∀ i x, (W i).1 x = χ x • T i x at hW
  have hWnorm (i : Fin 2) (x : M) : tracefreeFieldMassNorm g (W i).1 x = |χ x| := by
    rw [← hsEmbedding_norm, hW i x, map_smul, norm_smul]
    by_cases hx : χ x = 0
    · simp only [hx, norm_zero, zero_mul, abs_zero]
    · have hxS : x ∈ (extChartAt model p).source :=
        hs (subset_tsupport χ (Function.mem_support.mpr hx))
      have hd := ((hframe x hxS).2.2 (tracefreeBasis g x)).1 i i
      have hn : tracefreeFieldMassNorm g (T i) x = 1 := by
        dsimp only [tracefreeFieldMassNorm]
        simp only [real_inner_self_eq_norm_sq, ite_true] at hd
        rw [hd, Real.sqrt_one]
      rw [hsEmbedding_norm g (T i) x, hn, mul_one, Real.norm_eq_abs]
  let f : Fin 2 → M → ℝ := fun i x ↦ (χ x)⁻¹ * tracefreeFieldMassPair g X (W i) x
  have hfm (i : Fin 2) : Measurable (f i) :=
    hχ.continuous.measurable.inv.mul (measurable_mass_pair g X hX (W i))
  have hfbound (i : Fin 2) (x : M) : ‖f i x‖ ≤ tracefreeFieldMassNorm g X x := by
    by_cases hx : χ x = 0
    · simp only [f, hx, inv_zero, zero_mul, norm_zero]
      exact Real.sqrt_nonneg _
    · calc
        ‖f i x‖ = |χ x|⁻¹ * ‖tracefreeFieldMassPair g X (W i) x‖ := by
          simp only [f, norm_mul, norm_inv, Real.norm_eq_abs]
        _ ≤ |χ x|⁻¹ * (tracefreeFieldMassNorm g X x * |χ x|) := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (abs_nonneg _))
          simpa only [hWnorm] using mass_pair_bound g X (W i) x
        _ = tracefreeFieldMassNorm g X x := by
          rw [mul_left_comm, inv_mul_cancel₀ (abs_ne_zero.mpr hx), mul_one]
  have hf (i : Fin 2) : MemLp (f i) (ENNReal.ofReal q) (riemannianVolume g) :=
    hXp.mono' (hfm i).aestronglyMeasurable (Eventually.of_forall (hfbound i))
  have hcoeff (i : Fin 2) (x : M) (hx : χ x ≠ 0) :
      f i x = ∑ k, inner ℝ (X x (tracefreeBasis g x k)) (T i x (tracefreeBasis g x k)) := by
    dsimp only [f, tracefreeFieldMassPair]
    simp only [hW i x, smul_apply, real_inner_smul_right,
      ← Finset.mul_sum]
    rw [← mul_assoc, inv_mul_cancel₀ hx, one_mul]
  have hrecon : ∀ᵐ x ∂riemannianVolume g, χ x • X x = ∑ i, f i x • (W i).1 x := by
    filter_upwards [hSTF] with x hx
    by_cases hχx : χ x = 0
    · simp only [hW, hχx, zero_smul, smul_zero, Finset.sum_const_zero]
    · have hxS := hs (subset_tsupport χ (Function.mem_support.mpr hχx))
      have he := ((hframe x hxS).2.2 (tracefreeBasis g x)).2 (X x) hx.1 hx.2
      calc
        χ x • X x = χ x • ∑ i, f i x • T i x := by
          congr 1
          simpa only [hcoeff _ x hχx] using he
        _ = ∑ i, f i x • (W i).1 x := by
          simp only [Finset.smul_sum, hW, smul_comm (χ x)]
  obtain ⟨D, hD⟩ := isCompact_univ.exists_bound_of_continuousOn hχ.continuous.continuousOn
  let C : ℝ := |D| + 1
  have hC : 0 < C := by positivity
  have hWC (i : Fin 2) (x : M) : tracefreeFieldMassNorm g (W i).1 x ≤ C := by
    rw [hWnorm, ← Real.norm_eq_abs]
    exact (hD x (mem_univ x)).trans ((le_abs_self D).trans (by dsimp [C]; linarith))
  have hu (i : Fin 2) := scalar_approx g q hq (f i) (hf i)
    (ε := ε / (2 * C)) (div_pos hε (mul_pos (by norm_num) hC))
  choose u hu using hu
  let V : TracefreeSmooth g := ∑ i, tracefreeSmoothMul g (u i) (W i)
  let r : M → ℝ := fun x ↦ ∑ i, C * ‖f i x - u i x‖
  have hr0 (x : M) : 0 ≤ r x := Finset.sum_nonneg (fun _ _ ↦ mul_nonneg hC.le (norm_nonneg _))
  have hri (i : Fin 2) : eLpNorm (fun x ↦ C * ‖f i x - u i x‖)
      (ENNReal.ofReal q) (riemannianVolume g) ≤ ENNReal.ofReal (ε / 2) := by
    have hum : MemLp (u i) (ENNReal.ofReal q) (riemannianVolume g) :=
      (u i : C(M, ℝ)).memLp (riemannianVolume g) ℝ
    have he : eLpNorm (fun x ↦ C * ‖f i x - u i x‖)
        (ENNReal.ofReal q) (riemannianVolume g) =
        ENNReal.ofReal C * eLpNorm (f i - (u i : M → ℝ))
          (ENNReal.ofReal q) (riemannianVolume g) := by
      change eLpNorm (C • (fun x ↦ ‖f i x - u i x‖)) _ _ = _
      rw [eLpNorm_const_smul]
      rw [show ‖C‖ₑ = ENNReal.ofReal C by rw [← ofReal_norm, Real.norm_eq_abs, abs_of_pos hC]]
      congr 1
      simpa only [Pi.sub_apply] using eLpNorm_norm (f i - (u i : M → ℝ))
        ((hf i).sub hum).aestronglyMeasurable
    rw [he]
    calc
      _ ≤ ENNReal.ofReal C * ENNReal.ofReal (ε / (2 * C)) := by gcongr; exact (hu i).le
      _ = ENNReal.ofReal (ε / 2) := by
        rw [← ENNReal.ofReal_mul hC.le]
        congr 1
        field_simp
  have hr : eLpNorm r (ENNReal.ofReal q) (riemannianVolume g) ≤ ENNReal.ofReal ε := by
    calc
      _ ≤ ∑ i, eLpNorm (fun x ↦ C * ‖f i x - u i x‖)
          (ENNReal.ofReal q) (riemannianVolume g) := eLpNorm_sum_le hqE
      _ ≤ ∑ _i : Fin 2, ENNReal.ofReal (ε / 2) := Finset.sum_le_sum (fun i _ ↦ hri i)
      _ = ENNReal.ofReal ε := by
        rw [Fin.sum_univ_two, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
  refine ⟨V, r, hr0, hr, ?_⟩
  filter_upwards [hrecon] with x hx
  have he : χ x • X x - V.1 x = ∑ i, (f i x - u i x) • (W i).1 x := by
    have hVx : V.1 x = ∑ i, u i x • (W i).1 x := by
      simp only [V, Fin.sum_univ_two]
      rfl
    rw [hx, hVx, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ ↦ (sub_smul _ _ _).symm)
  rw [← hsEmbedding_norm, he, map_sum]
  calc
    ‖∑ i, hsEmbedding g x ((f i x - u i x) • (W i).1 x)‖ ≤
        ∑ i, ‖hsEmbedding g x ((f i x - u i x) • (W i).1 x)‖ := norm_sum_le _ _
    _ ≤ r x := by
      apply Finset.sum_le_sum
      intro i _
      rw [map_smul, norm_smul, hsEmbedding_norm]
      exact (mul_le_mul_of_nonneg_left (hWC i x) (norm_nonneg _)).trans_eq (mul_comm _ _)

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem smooth_sum_apply (g : SmoothMetric M) {ι : Type*}
    (s : Finset ι) (W : ι → TracefreeSmooth g) (x : M) :
    (∑ i ∈ s, W i).1 x = ∑ i ∈ s, (W i).1 x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    change (W i).1 x + (∑ j ∈ s, W j).1 x = _
    rw [ih]

/-- Smooth metric-self-adjoint trace-zero tangent endomorphisms are dense in
every finite intrinsic `Lq` space, `q ≥ 1`, for the original Riemannian volume. -/
theorem exists_smooth_tracefree_Lp_approx (g : SmoothMetric M) :
    let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∀ q : ℝ, 1 ≤ q →
      ∀ X : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x,
        SectionChartMeasurable (F := Plane →L[ℝ] Plane) X →
        MemLp (tracefreeFieldMassNorm g X) (ENNReal.ofReal q) (riemannianVolume g) →
        (∀ᵐ x ∂riemannianVolume g,
          (∀ v w : TangentSpace model x, inner ℝ (X x v) w = inner ℝ v (X x w)) ∧
          LinearMap.trace ℝ (TangentSpace model x) (X x).toLinearMap = 0) →
        ∀ ε : ℝ, 0 < ε → ∃ V : TracefreeSmooth g,
          eLpNorm (tracefreeFieldMassNorm g (fun x ↦ X x - V.1 x))
            (ENNReal.ofReal q) (riemannianVolume g) < ENNReal.ofReal ε := by
  classical
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  dsimp only
  intro q hq X hX hXp hSTF ε hε
  have hqE : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq
  obtain ⟨n, p, χ, hχ, _, _, hs, hsum⟩ := exists_finite_chart_partition (M := M)
  let δ : ℝ := ε / (n + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hlocal (i : Fin n) := localized_approx g q hq (p i) (χ i) (hχ i)
    (hs i) X hX hXp hSTF δ hδ
  choose Y r _hr0 hr herr using hlocal
  let Z : TracefreeSmooth g := ∑ i, Y i
  refine ⟨Z, ?_⟩
  have hm := measurable_error g X hX hXp.aestronglyMeasurable Z
  have hpoint : ∀ᵐ x ∂riemannianVolume g,
      tracefreeFieldMassNorm g (fun x ↦ X x - Z.1 x) x ≤ ∑ i, r i x := by
    have hall : ∀ᵐ x ∂riemannianVolume g, ∀ i,
        tracefreeFieldMassNorm g (fun x ↦ χ i x • X x - (Y i).1 x) x ≤ r i x :=
      ae_all_iff.mpr herr
    filter_upwards [hall] with x hx
    have he : X x - Z.1 x = ∑ i, (χ i x • X x - (Y i).1 x) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, one_smul]
      congr 1
      exact smooth_sum_apply g Finset.univ Y x
    rw [← hsEmbedding_norm, he, map_sum]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [hsEmbedding_norm g (fun y ↦ χ i y • X y - (Y i).1 y) x]
    exact hx i
  calc
    eLpNorm (tracefreeFieldMassNorm g (fun x ↦ X x - Z.1 x))
        (ENNReal.ofReal q) (riemannianVolume g) ≤
        eLpNorm (∑ i, r i) (ENNReal.ofReal q) (riemannianVolume g) := by
      apply eLpNorm_mono_ae_real hm
      filter_upwards [hpoint] with x hx
      simpa only [Real.norm_eq_abs, tracefreeFieldMassNorm, abs_of_nonneg (Real.sqrt_nonneg _),
        Finset.sum_apply] using hx
    _ ≤ ∑ i, eLpNorm (r i) (ENNReal.ofReal q) (riemannianVolume g) := eLpNorm_sum_le hqE
    _ ≤ ∑ _i : Fin n, ENNReal.ofReal δ := Finset.sum_le_sum (fun i _ ↦ hr i)
    _ = ENNReal.ofReal ((n : ℝ) * δ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
    _ < ENNReal.ofReal ε := by
      apply (ENNReal.ofReal_lt_ofReal_iff hε).mpr
      have hcancel : ((n : ℝ) + 1) * δ = ε := by
        dsimp only [δ]
        exact mul_div_cancel₀ _ (by positivity)
      nlinarith

end CriticalPoint
