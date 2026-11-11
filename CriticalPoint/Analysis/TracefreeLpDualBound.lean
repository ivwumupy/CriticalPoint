module

public import CriticalPoint.Spectral.TracefreeFieldData
public import CriticalPoint.Analysis.TracefreePairingRegularity
public import CriticalPoint.Geometry.RiemannianVolumeFinite
import CriticalPoint.Analysis.TracefreeLpDensity
public import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Tactic

/-!
# Intrinsic tensor Lp bounds from smooth tracefree tests

On the original compact Hausdorff smooth Borel surface with its smooth metric,
let T be a chart-measurable tangent endomorphism with Hilbert--Schmidt norm in
L2, metric-self-adjoint and trace-zero almost everywhere. For every real
1 < p < 2, a bound on its pairings with all smooth symmetric tracefree tensors
by C times their conjugate Lq norm gives the intrinsic Lp bound with the same
constant C. The metric instance is literally `⟨g.toRiemannianMetric⟩`; the norm,
pairing, and Riemannian volume are the existing production definitions.

Finite volume first gives Lp membership from the given L2 hypothesis. Choose
a Borel representative of the norming scalar |T|^(p-2) and multiply T by it.
The resulting field is almost everywhere symmetric tracefree, has Lq norm
||T||p^(p-1), and pairs with T to ||T||p^p. The proved smooth tensor density
`exists_smooth_tracefree_Lp_approx` and Holder's inequality extend the test
bound to this field without losing a constant. Real-power cancellation then
gives the asserted estimate, including zero norms and zero-volume surfaces.

A pointwise Hilbert--Schmidt embedding gives the norm and pairing identities.
For a smooth symmetric test V, the pairing equals trace(V composed with T);
actual Hom trivializations and a finite chart cover prove its measurability.
This requires no measurable choice of an orthonormal frame. Smooth-test norms
are continuous by `tracefreeIntegrand_continuous`.

Source: Gu--Yau, `critical-points.pdf`, Theorem 3.6, p. 12, the final
smooth-test duality and density step. This supplies the intrinsic analytic
estimate for the all-exponent tensor correction assembly.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section
open Bundle MeasureTheory Filter Set
open scoped Manifold ContDiff Topology ENNReal
noncomputable section
namespace CriticalPoint

local instance tracefreeLpDualBoundEndNormed : NormedAddCommGroup (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance tracefreeLpDualBoundEndSpace : NormedSpace ℝ (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M]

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

private theorem holder_conjugate {p : ℝ} (hp : 1 < p) :
    ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal (p / (p - 1))) 1 := by
  apply ENNReal.HolderTriple.of_toReal
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < p / (p - 1) := div_pos hp0 (sub_pos.mpr hp)
  simp only [ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_ofReal hq0.le,
    ENNReal.toReal_one]
  constructor
  · field_simp
    ring
  · exact hp0
  · exact hq0

private theorem scalar_holder_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p q : ℝ≥0∞} [ENNReal.HolderTriple p q 1] {f a b : α → ℝ}
    (hf : AEStronglyMeasurable f μ) (ha : MemLp a p μ) (hb : MemLp b q μ)
    (hab : ∀ x, ‖f x‖ ≤ ‖a x‖ * ‖b x‖) :
    Integrable f μ ∧ |∫ x, f x ∂μ| ≤
      (eLpNorm a p μ).toReal * (eLpNorm b q μ).toReal := by
  have hi : Integrable (fun x ↦ ‖a x‖ * ‖b x‖) μ := ha.norm.integrable_mul hb.norm
  have hfi : Integrable f μ := hi.mono' hf (Eventually.of_forall hab)
  refine ⟨hfi, ?_⟩
  have hnorm : eLpNorm f 1 μ ≤ eLpNorm a p μ * eLpNorm b q μ := by
    apply (eLpNorm_mono_ae hf (g := fun x ↦ ‖a x‖ * ‖b x‖)
      (Eventually.of_forall ?_)).trans
    · have h := eLpNorm_smul_le_mul_eLpNorm ha.aestronglyMeasurable.norm
        hb.aestronglyMeasurable.norm (p := p) (q := q) (r := 1)
      rw [eLpNorm_norm a ha.aestronglyMeasurable,
        eLpNorm_norm b hb.aestronglyMeasurable] at h
      convert h using 1
    · intro x
      simpa only [norm_mul, norm_norm] using hab x
  calc
    |∫ x, f x ∂μ| ≤ ∫ x, ‖f x‖ ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm f
    _ = (eLpNorm f 1 μ).toReal := by
      rw [eLpNorm_one_eq_lintegral_enorm hf, integral_norm_eq_lintegral_enorm hf]
    _ ≤ _ := by
      rw [← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top ha.eLpNorm_ne_top hb.eLpNorm_ne_top) hnorm

private theorem norming_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) {p : ℝ} (hp : 1 < p) : ‖(‖v‖ ^ (p - 2)) • v‖ = ‖v‖ ^ (p - 1) := by
  by_cases hv : v = 0
  · simp [hv, Real.zero_rpow (ne_of_gt (sub_pos.mpr hp))]
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  calc
    ‖v‖ ^ (p - 2) * ‖v‖ = ‖v‖ ^ (p - 2) * ‖v‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = ‖v‖ ^ (p - 2 + 1) := (Real.rpow_add hn _ _).symm
    _ = ‖v‖ ^ (p - 1) := by congr 1; ring

private theorem norming_pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) {p : ℝ} (hp : 1 < p) : inner ℝ v ((‖v‖ ^ (p - 2)) • v) = ‖v‖ ^ p := by
  by_cases hv : v = 0
  · simp [hv, Real.zero_rpow (ne_of_gt (zero_lt_one.trans hp))]
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [inner_smul_right, real_inner_self_eq_norm_sq]
  calc
    ‖v‖ ^ (p - 2) * ‖v‖ ^ 2 = ‖v‖ ^ (p - 2) * ‖v‖ ^ (2 : ℝ) := by rw [Real.rpow_two]
    _ = ‖v‖ ^ (p - 2 + 2) := (Real.rpow_add hn _ _).symm
    _ = ‖v‖ ^ p := by congr 1; ring

private theorem norm_power_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} (hp : 0 < p) {f : α → ℝ} (hf : MemLp f (ENNReal.ofReal p) μ) :
    (∫ x, ‖f x‖ ^ p ∂μ) = (eLpNorm f (ENNReal.ofReal p) μ).toReal ^ p := by
  have hI : 0 ≤ ∫ x, ‖f x‖ ^ p ∂μ := integral_nonneg (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
  have hN : (eLpNorm f (ENNReal.ofReal p) μ).toReal = (∫ x, ‖f x‖ ^ p ∂μ) ^ p⁻¹ := by
    rw [MemLp.eLpNorm_eq_integral_rpow_norm (ne_of_gt (ENNReal.ofReal_pos.mpr hp)) ENNReal.ofReal_ne_top hf]
    simp only [ENNReal.toReal_ofReal hp.le, ENNReal.toReal_ofReal (Real.rpow_nonneg hI _)]
  rw [hN, ← Real.rpow_mul hI, inv_mul_cancel₀ hp.ne', Real.rpow_one]

private def hsVec (g : SmoothMetric M)
    (A : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x) (x : M) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ A x (tracefreeBasis g x i))

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem hsVec_norm (g : SmoothMetric M)
    (A : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x) (x : M) :
    let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ‖hsVec g A x‖ = tracefreeFieldMassNorm g A x := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  dsimp only
  rw [← Real.sqrt_sq (norm_nonneg (hsVec g A x)), PiLp.norm_sq_eq_of_L2]
  rfl

private def fieldPair (g : SmoothMetric M)
    (A B : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x) (x : M) : ℝ :=
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  inner ℝ (hsVec g A x) (hsVec g B x)

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem fieldPair_smooth (g : SmoothMetric M)
    (A : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (V : TracefreeSmooth g) : fieldPair g A V.1 = tracefreeFieldMassPair g A V := by
  rfl

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem fieldPair_bound (g : SmoothMetric M)
    (A B : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x) (x : M) :
    ‖fieldPair g A B x‖ ≤ tracefreeFieldMassNorm g A x * tracefreeFieldMassNorm g B x := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  simpa only [fieldPair, hsVec_norm] using
    norm_inner_le_norm (𝕜 := ℝ) (hsVec g A x) (hsVec g B x)

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem fieldPair_sub (g : SmoothMetric M)
    (A B D : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x) (x : M) :
    fieldPair g A (fun x ↦ B x - D x) x = fieldPair g A B x - fieldPair g A D x := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  change inner ℝ (hsVec g A x) (hsVec g B x - hsVec g D x) = _
  exact inner_sub_right _ _ _

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem mass_triangle (g : SmoothMetric M)
    (A B : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x) (x : M) :
    tracefreeFieldMassNorm g B x ≤ tracefreeFieldMassNorm g A x +
      tracefreeFieldMassNorm g (fun x ↦ A x - B x) x := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  simp only [← hsVec_norm]
  have h := norm_add_le (hsVec g A x) (hsVec g B x - hsVec g A x)
  rw [add_sub_cancel, norm_sub_rev] at h
  exact h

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
    (V : TracefreeSmooth g) : Measurable (fieldPair g A V.1) := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have he : fieldPair g A V.1 = fun x ↦ LinearMap.trace ℝ (TangentSpace model x)
      ((V.1 x).comp (A x)).toLinearMap := by
    funext x
    rw [LinearMap.trace_eq_sum_inner _ (tracefreeBasis g x)]
    change (∑ i, inner ℝ (A x (tracefreeBasis g x i)) (V.1 x (tracefreeBasis g x i))) = _
    apply Finset.sum_congr rfl
    intro i _
    change inner ℝ (A x _) (V.1 x _) = inner ℝ _ (V.1 x (A x _))
    rw [← V.selfAdjoint g]
    exact real_inner_comm _ _
  rw [he]
  exact measurable_trace_comp g A hA V

omit [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem chart_measurable_smul
    (a : M → ℝ) (ha : Measurable a)
    (A : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (hA : SectionChartMeasurable (F := Plane →L[ℝ] Plane) A) :
    SectionChartMeasurable (F := Plane →L[ℝ] Plane) (fun x ↦ a x • A x) := by
  intro p
  let e := trivializationAt (Plane →L[ℝ] Plane)
    (fun x : M ↦ TangentSpace model x →L[ℝ] TangentSpace model x) p
  convert (ha.comp measurable_subtype_coe).smul (hA p) using 1
  funext x
  exact (e.linear ℝ x.2).map_smul (a x.1) (A x.1)

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private theorem mass_nonneg (g : SmoothMetric M)
    (A : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x) (x : M) :
    0 ≤ tracefreeFieldMassNorm g A x := Real.sqrt_nonneg _

private theorem extend_test_bound (g : SmoothMetric M) :
    let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∀ p : ℝ, 1 < p →
    ∀ T : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x,
      SectionChartMeasurable (F := Plane →L[ℝ] Plane) T →
      MemLp (tracefreeFieldMassNorm g T) (ENNReal.ofReal p) (riemannianVolume g) →
      ∀ C : ℝ, 0 ≤ C →
      (∀ V : TracefreeSmooth g,
        |∫ x, tracefreeFieldMassPair g T V x ∂riemannianVolume g| ≤
          C * (eLpNorm (tracefreeFieldMassNorm g V.1)
            (ENNReal.ofReal (p / (p - 1))) (riemannianVolume g)).toReal) →
      ∀ X : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x,
      SectionChartMeasurable (F := Plane →L[ℝ] Plane) X →
      MemLp (tracefreeFieldMassNorm g X) (ENNReal.ofReal (p / (p - 1)))
        (riemannianVolume g) →
      (∀ᵐ x ∂riemannianVolume g,
        (∀ v w : TangentSpace model x, inner ℝ (X x v) w = inner ℝ v (X x w)) ∧
        LinearMap.trace ℝ (TangentSpace model x) (X x).toLinearMap = 0) →
      Integrable (fieldPair g T X) (riemannianVolume g) →
      |∫ x, fieldPair g T X x ∂riemannianVolume g| ≤
        C * (eLpNorm (tracefreeFieldMassNorm g X)
          (ENNReal.ofReal (p / (p - 1))) (riemannianVolume g)).toReal := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  dsimp only
  intro p hp T hT hTp C hC htest X hX hXq hXstf hXi
  let μ := riemannianVolume g
  let q := p / (p - 1)
  let R := (eLpNorm (tracefreeFieldMassNorm g T) (ENNReal.ofReal p) μ).toReal
  have hR : 0 ≤ R := ENNReal.toReal_nonneg
  have hq : 1 ≤ q := (le_div_iff₀ (sub_pos.mpr hp)).mpr (by linarith)
  let : ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal q) 1 :=
    holder_conjugate hp
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := ε / (R + C + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨V, herr⟩ := exists_smooth_tracefree_Lp_approx g q hq X hX hXq hXstf δ hδ
  let E := tracefreeFieldMassNorm g (fun x ↦ X x - V.1 x)
  have hE : MemLp E (ENNReal.ofReal q) μ := herr.trans ENNReal.ofReal_lt_top
  have hEδ : (eLpNorm E (ENNReal.ofReal q) μ).toReal ≤ δ := by
    simpa only [ENNReal.toReal_ofReal hδ.le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top herr.le
  have hVq : MemLp (tracefreeFieldMassNorm g V.1) (ENNReal.ofReal q) μ :=
    (smooth_norm_continuous g V).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hVi : Integrable (fieldPair g T V.1) μ :=
    (scalar_holder_bound (measurable_mass_pair g T hT V).aestronglyMeasurable
      hTp hVq (fun x ↦ by
        simpa only [Real.norm_of_nonneg (mass_nonneg g T x),
          Real.norm_of_nonneg (mass_nonneg g V.1 x)] using fieldPair_bound g T V.1 x)).1
  have hpair : |(∫ x, fieldPair g T X x ∂μ) - (∫ x, fieldPair g T V.1 x ∂μ)| ≤
      R * (eLpNorm E (ENNReal.ofReal q) μ).toReal := by
    rw [← integral_sub hXi hVi]
    apply (scalar_holder_bound (hXi.sub hVi).aestronglyMeasurable hTp hE ?_).2
    intro x
    simp only [E, Pi.sub_apply, Real.norm_of_nonneg (mass_nonneg g T x),
      Real.norm_of_nonneg (mass_nonneg g (fun x ↦ X x - V.1 x) x), ← fieldPair_sub]
    exact fieldPair_bound g T (fun x ↦ X x - V.1 x) x
  have hnorm : (eLpNorm (tracefreeFieldMassNorm g V.1) (ENNReal.ofReal q) μ).toReal ≤
      (eLpNorm (tracefreeFieldMassNorm g X) (ENNReal.ofReal q) μ).toReal + δ := by
    have htri : eLpNorm (tracefreeFieldMassNorm g V.1) (ENNReal.ofReal q) μ ≤
        eLpNorm (tracefreeFieldMassNorm g X) (ENNReal.ofReal q) μ +
          eLpNorm E (ENNReal.ofReal q) μ := by
      apply (eLpNorm_mono_real hVq.aestronglyMeasurable
        (g := tracefreeFieldMassNorm g X + E) ?_).trans
        (eLpNorm_add_le (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq))
      intro x
      simpa only [Real.norm_of_nonneg (mass_nonneg g V.1 x), Pi.add_apply] using
        mass_triangle g X V.1 x
    have hr := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨hXq.eLpNorm_ne_top, hE.eLpNorm_ne_top⟩) htri
    rw [ENNReal.toReal_add hXq.eLpNorm_ne_top hE.eLpNorm_ne_top] at hr
    exact hr.trans (add_le_add le_rfl hEδ)
  have hpairδ := hpair.trans (mul_le_mul_of_nonneg_left hEδ hR)
  have htestV := (htest V).trans (mul_le_mul_of_nonneg_left hnorm hC)
  rw [← fieldPair_smooth] at htestV
  have hsum := abs_add_le
    ((∫ x, fieldPair g T X x ∂μ) - (∫ x, fieldPair g T V.1 x ∂μ))
    (∫ x, fieldPair g T V.1 x ∂μ)
  rw [sub_add_cancel] at hsum
  have hδbound : (R + C) * δ ≤ ε := by
    have hmul : (R + C + 1) * δ = ε := by
      dsimp [δ]
      field_simp
    nlinarith
  nlinarith

/-- A smooth-test bound gives the exact intrinsic Lp bound for an actual L2
metric-self-adjoint trace-zero tensor, for every real `1 < p < 2`. -/
theorem eLpNorm_tracefree_le_of_smooth_test_bound (g : SmoothMetric M) :
    let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∀ p : ℝ, 1 < p → p < 2 →
    ∀ T : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x,
      SectionChartMeasurable (F := Plane →L[ℝ] Plane) T →
      MemLp (tracefreeFieldMassNorm g T) 2 (riemannianVolume g) →
      (∀ᵐ x ∂riemannianVolume g,
        (∀ v w : TangentSpace model x, inner ℝ (T x v) w = inner ℝ v (T x w)) ∧
        LinearMap.trace ℝ (TangentSpace model x) (T x).toLinearMap = 0) →
      ∀ C : ℝ, 0 ≤ C →
      (∀ V : TracefreeSmooth g,
        |∫ x, tracefreeFieldMassPair g T V x ∂riemannianVolume g| ≤
          C * (eLpNorm (tracefreeFieldMassNorm g V.1)
            (ENNReal.ofReal (p / (p - 1))) (riemannianVolume g)).toReal) →
      eLpNorm (tracefreeFieldMassNorm g T) (ENNReal.ofReal p) (riemannianVolume g) ≤
        ENNReal.ofReal C := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  dsimp only
  intro p hp hp2 T hT hT2 hstf C hC htest
  let μ := riemannianVolume g
  let f := tracefreeFieldMassNorm g T
  let q := p / (p - 1)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq0 : 0 < q := div_pos hp0 hp1
  have hfp : MemLp f (ENNReal.ofReal p) μ := hT2.mono_exponent (by
    exact_mod_cast ENNReal.ofReal_le_ofReal hp2.le)
  have hpow : ENNReal.ofReal q * ENNReal.ofReal (p - 1) = ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_mul hq0.le, div_mul_cancel₀ _ hp1.ne']
  have ham : AEMeasurable (fun x ↦ ‖f x‖ ^ (p - 2)) μ :=
    hfp.aestronglyMeasurable.aemeasurable.norm.pow_const _
  let a := ham.mk (fun x ↦ ‖f x‖ ^ (p - 2))
  let X : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x :=
    fun x ↦ a x • T x
  have hXm : SectionChartMeasurable (F := Plane →L[ℝ] Plane) X :=
    chart_measurable_smul a ham.measurable_mk T hT
  have hfN (x : M) : ‖f x‖ = ‖hsVec g T x‖ := by
    rw [hsVec_norm, Real.norm_of_nonneg (mass_nonneg g T x)]
  have hnorm : tracefreeFieldMassNorm g X =ᵐ[μ] (fun x ↦ ‖f x‖ ^ (p - 1)) := by
    filter_upwards [ham.ae_eq_mk] with x hx
    change ‖f x‖ ^ (p - 2) = a x at hx
    rw [← hsVec_norm]
    change ‖a x • hsVec g T x‖ = _
    rw [← hx, hfN]
    exact norming_norm (hsVec g T x) hp
  have hpair : fieldPair g T X =ᵐ[μ] (fun x ↦ ‖f x‖ ^ p) := by
    filter_upwards [ham.ae_eq_mk] with x hx
    change ‖f x‖ ^ (p - 2) = a x at hx
    change inner ℝ (hsVec g T x) (a x • hsVec g T x) = _
    rw [← hx, hfN]
    exact norming_pair (hsVec g T x) hp
  have hXstf : ∀ᵐ x ∂μ,
      (∀ v w : TangentSpace model x, inner ℝ (X x v) w = inner ℝ v (X x w)) ∧
      LinearMap.trace ℝ (TangentSpace model x) (X x).toLinearMap = 0 := by
    filter_upwards [hstf] with x hx
    constructor
    · intro v w
      change inner ℝ (a x • T x v) w = inner ℝ v (a x • T x w)
      rw [real_inner_smul_left, inner_smul_right, hx.1]
    · change LinearMap.trace ℝ (TangentSpace model x) (a x • (T x).toLinearMap) = 0
      rw [map_smul, hx.2, smul_zero]
  have hnormLp : eLpNorm (tracefreeFieldMassNorm g X) (ENNReal.ofReal q) μ =
      eLpNorm f (ENNReal.ofReal p) μ ^ (p - 1) := by
    rw [eLpNorm_congr_ae hnorm, eLpNorm_norm_rpow f hfp.aestronglyMeasurable hp1, hpow]
  have hXq : MemLp (tracefreeFieldMassNorm g X) (ENNReal.ofReal q) μ := by
    change eLpNorm _ _ _ < ⊤
    rw [hnormLp]
    exact ENNReal.rpow_lt_top_of_nonneg hp1.le hfp.eLpNorm_ne_top
  have hXi : Integrable (fieldPair g T X) μ := by
    have hi := hfp.integrable_norm_rpow (ne_of_gt (ENNReal.ofReal_pos.mpr hp0))
      ENNReal.ofReal_ne_top
    simp only [ENNReal.toReal_ofReal hp0.le] at hi
    exact hi.congr hpair.symm
  have hbound := extend_test_bound g p hp T hT hfp C hC htest
    X hXm hXq hXstf hXi
  have hpairInt : (∫ x, fieldPair g T X x ∂μ) =
      (eLpNorm f (ENNReal.ofReal p) μ).toReal ^ p := by
    rw [integral_congr_ae hpair]
    exact norm_power_integral hp0 hfp
  change |∫ x, fieldPair g T X x ∂μ| ≤ C *
    (eLpNorm (tracefreeFieldMassNorm g X) (ENNReal.ofReal q) μ).toReal at hbound
  rw [hpairInt, abs_of_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _),
    hnormLp] at hbound
  simp only [← ENNReal.toReal_rpow] at hbound
  let R := (eLpNorm f (ENNReal.ofReal p) μ).toReal
  have hR0 : 0 ≤ R := ENNReal.toReal_nonneg
  have hRC : R ≤ C := by
    by_cases hz : R = 0
    · simpa only [hz] using hC
    have hR : 0 < R := lt_of_le_of_ne hR0 (Ne.symm hz)
    have hRpow : R ^ p = R * R ^ (p - 1) := by
      calc
        R ^ p = R ^ (1 + (p - 1)) := by congr 1; ring
        _ = R * R ^ (p - 1) := by rw [Real.rpow_add hR, Real.rpow_one]
    change R ^ p ≤ C * R ^ (p - 1) at hbound
    rw [hRpow] at hbound
    exact (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hR _)).mp hbound
  apply (ENNReal.toReal_le_toReal hfp.eLpNorm_ne_top ENNReal.ofReal_ne_top).mp
  simpa only [ENNReal.toReal_ofReal hC] using hRC

end CriticalPoint
