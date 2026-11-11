module

public import CriticalPoint.Spectral.TracefreeH1
public import CriticalPoint.Analysis.TracefreePairingRegularity
public import CriticalPoint.Geometry.EndomorphismCoordinates
public import CriticalPoint.Geometry.ChartScalarLocalization
import CriticalPoint.Analysis.H1ChartLocalization
import CriticalPoint.Geometry.EndomorphismDerivativeSmoothness
import CriticalPoint.Geometry.MetricChartUniformBounds
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Actual raw chart fields of trace-free tensors

For the original smooth metric on a compact Hausdorff smooth Borel surface,
a native smooth scalar cutoff with closed support in the true chart source
produces three genuine plane fields from each native smooth trace-free tensor.
The mass field C is the zero extension of `χ τUτ⁻¹`; the derivative field N is
the zero extension of `χ τ(∇U(τ⁻¹v))(τ⁻¹w)`, with direction first and tensor
input second. The correction R is exactly `dC - N`. The proved coordinate
Levi-Civita formula identifies it with the cutoff derivative and the two actual
Christoffel terms. No division by the cutoff is used.

All three fields are genuinely smooth, compactly supported in the exact image
of the cutoff's closed support, real-linear in the original smooth tensor, and
in native plane L2. The principal `tracefreeChartRaw_estimates` chooses one
constant before the tensor and bounds C and R by the original mass seminorm,
and N by the original covariant-derivative seminorm. Sharp Hilbert--Schmidt
application estimates bound native coordinate operator norms; the norms are
not identified. Genuine compact chart metric and density bounds transfer the
actual geometric integrals to the canonical planar measure. The correction
estimate uses compact bounds on the actual Christoffel and cutoff derivative
coefficients, so it depends only on mass, not on derivatives of the tensor.

These are the raw geometric inputs for native tensor-completion chart maps and
finite-atlas norm comparison in the trace-free tensor realization behind
Gu--Yau, `critical-points.pdf`, Proposition 3.6. Completion extensions, weak
derivative test identities, global measurable field realization, and elliptic
regularity are separate results. No bounded-map premise or replacement measure,
metric, connection, or tensor space is introduced here.
-/

public section

open Bundle ContinuousLinearMap MeasureTheory Set Filter
open scoped Manifold ContDiff Topology
noncomputable section
namespace CriticalPoint

local instance chartEndNormed : NormedAddCommGroup (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance chartEndSpace : NormedSpace ℝ (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedSpace
local instance chartDerivativeEndNormed : NormedAddCommGroup (Plane →L[ℝ] (Plane →L[ℝ] Plane)) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance chartDerivativeEndSpace : NormedSpace ℝ (Plane →L[ℝ] (Plane →L[ℝ] Plane)) :=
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

private lemma hs_bilinear_apply_le {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (b : OrthonormalBasis (Fin 2) ℝ E) (A : E →L[ℝ] E →L[ℝ] F) (v w : E) :
    ‖A v w‖ ^ 2 ≤ (∑ i, ∑ j, ‖A (b i) (b j)‖ ^ 2) * ‖v‖ ^ 2 * ‖w‖ ^ 2 := by
  have h₁ := hs_apply_le b (A.flip w) v
  change ‖A v w‖ ^ 2 ≤ (∑ i, ‖A (b i) w‖ ^ 2) * ‖v‖ ^ 2 at h₁
  have hsum : (∑ i, ‖A (b i) w‖ ^ 2) ≤
      (∑ i, ∑ j, ‖A (b i) (b j)‖ ^ 2) * ‖w‖ ^ 2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ hs_apply_le b (A (b i)) w
  calc
    _ ≤ _ := h₁
    _ ≤ ((∑ i, ∑ j, ‖A (b i) (b j)‖ ^ 2) * ‖w‖ ^ 2) * ‖v‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hsum (sq_nonneg _)
    _ = _ := by ring

private lemma hs_bilinear_opNorm_le {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (b : OrthonormalBasis (Fin 2) ℝ E) (A : E →L[ℝ] E →L[ℝ] F) :
    ‖A‖ ≤ Real.sqrt (∑ i, ∑ j, ‖A (b i) (b j)‖ ^ 2) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  exact hs_bilinear_apply_le b A v w

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

private def localize {F : Type*} [Zero F] (p : M) (f : M → F) : Plane → F :=
  let U : TopologicalSpace.Opens Plane := ⟨(extChartAt model p).target, isOpen_extChartAt_target p⟩
  Subtype.val.extend (fun z : U ↦ f ((extChartAt model p).symm z)) 0

omit [IsManifold model ∞ M] in
private lemma localize_on {F : Type*} [Zero F] (p : M) (f : M → F) {z : Plane}
    (hz : z ∈ (extChartAt model p).target) : localize p f z = f ((extChartAt model p).symm z) := by
  dsimp only [localize]
  exact Subtype.val_injective.extend_apply _ _ ⟨z, hz⟩

omit [IsManifold model ∞ M] in
private lemma localize_off {F : Type*} [Zero F] (p : M) (f : M → F) {z : Plane}
    (hz : z ∉ (extChartAt model p).target) : localize p f z = 0 := by
  dsimp only [localize]
  refine Function.extend_apply' _ _ _ ?_
  rintro ⟨w, hw⟩
  exact hz (hw ▸ w.property)

omit [IsManifold model ∞ M] in
private lemma localize_add {F : Type*} [AddZeroClass F] (p : M) (f h : M → F) :
    localize p (f+h) = localize p f + localize p h := by
  funext z
  by_cases hz : z ∈ (extChartAt model p).target
  · simp only [localize_on p _ hz, Pi.add_apply]
  · simp only [localize_off p _ hz, Pi.add_apply, add_zero]

omit [IsManifold model ∞ M] in
private lemma localize_smul {F : Type*} [AddCommMonoid F] [Module ℝ F]
    (p : M) (r : ℝ) (f : M → F) : localize p (r • f) = r • localize p f := by
  funext z
  by_cases hz : z ∈ (extChartAt model p).target
  · simp only [localize_on p _ hz, Pi.smul_apply]
  · simp only [localize_off p _ hz, Pi.smul_apply, smul_zero]

omit [IsManifold model ∞ M] in
private lemma localize_norm {F : Type*} [NormedAddCommGroup F]
    (p : M) (f : M → F) (z : Plane) :
    ‖localize p f z‖ = chartScalarLocalization p (fun x ↦ ‖f x‖) z := by
  change ‖localize p f z‖ = localize p (fun x ↦ ‖f x‖) z
  by_cases hz : z ∈ (extChartAt model p).target
  · simp only [localize_on p _ hz]
  · simp only [localize_off p _ hz, norm_zero]

private lemma localize_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : M) (χ : M → ℝ) (hχc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ (extChartAt model p).source) (f : M → F)
    (hf : ContMDiffOn model 𝓘(ℝ, F) ∞ f (extChartAt model p).source)
    (hfs : Function.support f ⊆ tsupport χ) :
    ContDiff ℝ ∞ (localize p f) ∧ HasCompactSupport (localize p f) ∧
      tsupport (localize p f) ⊆ (extChartAt model p).target := by
  let e := extChartAt model p
  let U : TopologicalSpace.Opens Plane := ⟨e.target, isOpen_extChartAt_target p⟩
  let H : U → F := fun z ↦ f (e.symm z)
  have hraw : ContMDiffOn model 𝓘(ℝ, F) ∞ (fun z : Plane ↦ f (e.symm z)) e.target :=
    hf.comp (contMDiffOn_extChartAt_symm (I := model) (n := ∞) p) (fun _ hz ↦ e.map_target hz)
  have hH : ContMDiff model 𝓘(ℝ, F) ∞ H := by
    intro z
    exact contMDiffAt_subtype_iff.mpr (hraw.contMDiffAt (U.isOpen.mem_nhds z.property))
  let K := tsupport χ
  let : CompactSpace K := isCompact_iff_compactSpace.mp hχc
  let j : K → U := fun x ↦ ⟨e x, e.map_source (hs x.property)⟩
  have hj : Continuous j :=
    Continuous.subtype_mk (((continuousOn_extChartAt (I := model) p).mono hs).domRestrict) _
  have hcompact : HasCompactSupport H := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_range hj)
    intro z hz
    refine ⟨⟨e.symm z, hfs hz⟩, ?_⟩
    exact Subtype.ext (e.right_inv z.property)
  exact ⟨contMDiff_iff_contDiff.mp (hH.extend_zero hcompact),
    hcompact.extend_zero continuous_subtype_val,
    (hcompact.tsupport_extend_zero_subset continuous_subtype_val).trans (Subtype.coe_image_subset _ _)⟩

omit [IsManifold model ∞ M] in
private lemma supported_continuous {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : M) (χ : M → ℝ) (hs : tsupport χ ⊆ (extChartAt model p).source) (f : M → F)
    (hf : ContMDiffOn model 𝓘(ℝ, F) ∞ f (extChartAt model p).source)
    (hfs : Function.support f ⊆ tsupport χ) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ tsupport χ
  · exact (hf.contMDiffAt ((isOpen_extChartAt_source p).mem_nhds (hs hx))).continuousAt
  · apply continuousAt_const.congr_of_eventuallyEq
    filter_upwards [isClosed_tsupport χ |>.isOpen_compl.mem_nhds hx] with y hy
    change f y = (0 : F)
    by_contra hn
    exact hy (hfs hn)

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

private lemma localize_eLpNorm_bound (g : SmoothMetric M) (p : M)
    (χ : M → ℝ) (hs : tsupport χ ⊆ (extChartAt model p).source) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (f : M → F), ContMDiffOn model 𝓘(ℝ, F) ∞ f (extChartAt model p).source →
      Function.support f ⊆ tsupport χ →
      eLpNorm (localize p f) 2 volume ≤ ENNReal.ofReal C * eLpNorm (fun x ↦ ‖f x‖) 2 (riemannianVolume g) := by
  let K := (extChartAt model p) '' tsupport χ
  have hcompact : HasCompactSupport χ := HasCompactSupport.of_compactSpace χ
  have hK : IsCompact K := hcompact.image_of_continuousOn ((continuousOn_extChartAt (I := model) p).mono hs)
  have hKt : K ⊆ (extChartAt model p).target := by
    rintro z ⟨x, hx, rfl⟩
    exact (extChartAt model p).map_source (hs hx)
  obtain ⟨C, hC, hbound⟩ := eLpNorm_chartScalarLocalization_compare g p K hK hKt 2 (by norm_num) (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro F _ _ f hf hfs
  have hfc : Continuous f := supported_continuous p χ hs f hf hfs
  have hsub : tsupport (fun x ↦ ‖f x‖) ⊆ tsupport χ := by
    apply closure_minimal _ (isClosed_tsupport χ)
    intro x hx
    exact hfs (norm_ne_zero_iff.mp hx)
  have hpoint := (hbound (fun x ↦ ‖f x‖) hfc.norm (hsub.trans hs) (image_mono hsub)).2
  have heq : eLpNorm (localize p f) 2 volume =
      eLpNorm (chartScalarLocalization p (fun x ↦ ‖f x‖)) 2 volume := by
    have hloc := localize_smooth p χ hcompact hs f hf hfs
    have hm : MemLp (localize p f) 2 volume :=
      hloc.1.continuous.memLp_of_hasCompactSupport hloc.2.1
    rw [← eLpNorm_norm _ hm.aestronglyMeasurable]
    congr 1
    funext z
    exact localize_norm p f z
  rw [heq]
  exact hpoint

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


omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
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


private def coordM (p : M)
    (U : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x) (x : M) : Plane →L[ℝ] Plane :=
  inCoordinates Plane (TangentSpace model : M → Type _) Plane
    (TangentSpace model : M → Type _) p x p x (U x)

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private lemma coordM_add (p : M)
    (U V : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x) :
    coordM p (U+V) = coordM p U + coordM p V := by
  funext x
  ext w
  simp only [coordM, inCoordinates, comp_apply, Pi.add_apply, add_apply, map_add]

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private lemma coordM_smul (p : M) (c : ℝ)
    (U : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x) :
    coordM p (c • U) = c • coordM p U := by
  funext x
  ext w
  simp only [coordM, inCoordinates, comp_apply, Pi.smul_apply, smul_apply, map_smul]

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private lemma coordM_smoothOn (p : M)
    (U : ∀ x : M, TangentSpace model x →L[ℝ] TangentSpace model x)
    (hU : ContMDiffOn model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane)
        (E := fun z : M ↦ TangentSpace model z →L[ℝ] TangentSpace model z) y (U y))
      (extChartAt model p).source) :
    ContMDiffOn model 𝓘(ℝ, Plane →L[ℝ] Plane) ∞ (coordM p U) (extChartAt model p).source := by
  intro x hx
  let e := trivializationAt (Plane →L[ℝ] Plane)
    (fun q : M ↦ TangentSpace model q →L[ℝ] TangentSpace model q) p
  have he : x ∈ e.baseSet := by
    simpa only [e, hom_trivializationAt_baseSet, TangentBundle.trivializationAt_baseSet,
      extChartAt_source, mem_inter_iff, and_self] using hx
  have hc := (e.contMDiffAt_section_iff (IB := model) (n := ∞) he).mp
    (hU.contMDiffAt ((isOpen_extChartAt_source p).mem_nhds hx))
  exact hc.contMDiffWithinAt

private def massField (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (U : TracefreeSmooth g) : M → Plane →L[ℝ] Plane := fun x ↦ χ x • coordM p U.1 x

private def massLocal (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (U : TracefreeSmooth g) : Plane → Plane →L[ℝ] Plane := localize p (massField g p χ U)

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private lemma massField_smoothOn (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (U : TracefreeSmooth g) :
    ContMDiffOn model 𝓘(ℝ, Plane →L[ℝ] Plane) ∞ (massField g p χ U) (extChartAt model p).source :=
  χ.contMDiff.contMDiffOn.smul (coordM_smoothOn p U.1 U.1.contMDiff.contMDiffOn)

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private lemma massField_support (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (U : TracefreeSmooth g) : Function.support (massField g p χ U) ⊆ tsupport (χ : M → ℝ) := by
  intro x hx
  apply subset_tsupport χ
  intro hz
  change (χ x : ℝ) • coordM p U.1 x ≠ (0 : Plane →L[ℝ] Plane) at hx
  rw [hz] at hx
  exact hx (zero_smul ℝ (coordM p U.1 x))

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] in
private lemma massLocal_regular (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source) (U : TracefreeSmooth g) :
    ContDiff ℝ ∞ (massLocal g p χ U) ∧ HasCompactSupport (massLocal g p χ U) ∧
      tsupport (massLocal g p χ U) ⊆ (extChartAt model p).target :=
  localize_smooth p χ (HasCompactSupport.of_compactSpace χ) hs (massField g p χ U)
    (massField_smoothOn g p χ U) (massField_support g p χ U)

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private lemma massLocal_add (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (U V : TracefreeSmooth g) : massLocal g p χ (U+V) = massLocal g p χ U + massLocal g p χ V := by
  have h : massField g p χ (U+V) = massField g p χ U + massField g p χ V := by
    change (fun x ↦ χ x • coordM p (U.1+V.1) x) = _
    rw [coordM_add]
    funext x
    exact smul_add _ _ _
  rw [massLocal, h, localize_add]
  rfl

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private lemma massLocal_smul (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (c : ℝ) (U : TracefreeSmooth g) : massLocal g p χ (c • U) = c • massLocal g p χ U := by
  have h : massField g p χ (c • U) = c • massField g p χ U := by
    change (fun x ↦ χ x • coordM p (c • U.1) x) = _
    rw [coordM_smul]
    funext x
    change (χ x : ℝ) • (c • coordM p U.1 x) = c • ((χ x : ℝ) • coordM p U.1 x)
    exact smul_comm _ _ _
  change localize p (massField g p χ (c • U)) = c • localize p (massField g p χ U)
  rw [h]
  exact localize_smul p c _

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private lemma coordM_norm_le (g : SmoothMetric M) (p : M) (U : TracefreeSmooth g)
    {x : M} (hx : x ∈ (extChartAt model p).source) :
    letI _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ‖coordM p U.1 x‖ ≤
      ‖(trivializationAt Plane (TangentSpace model : M → Type _) p).continuousLinearMapAt ℝ x‖ *
      ‖(trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ x‖ *
      Real.sqrt (tracefreeMassIntegrand g U U x) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  have he : x ∈ τ.baseSet := by
    simpa only [τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hx
  have hrep : coordM p U.1 x = (τ.continuousLinearMapAt ℝ x).comp ((U.1 x).comp (τ.symmL ℝ x)) := rfl
  rw [hrep]
  calc
    _ ≤ ‖τ.continuousLinearMapAt ℝ x‖ * (‖U.1 x‖ * ‖τ.symmL ℝ x‖) :=
      (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ ‖τ.continuousLinearMapAt ℝ x‖ *
        (Real.sqrt (tracefreeMassIntegrand g U U x) * ‖τ.symmL ℝ x‖) := by
      gcongr
      simpa only [tracefreeMassIntegrand, real_inner_self_eq_norm_sq] using
        hs_opNorm_le (tracefreeBasis g x) (U.1 x)
    _ = _ := by ring

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] in
private lemma massField_bound (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (U : TracefreeSmooth g) (x : M),
      ‖massField g p χ U x‖ ≤ B * Real.sqrt (tracefreeMassIntegrand g U U x) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let K := (extChartAt model p) '' tsupport (χ : M → ℝ)
  have hK : IsCompact K := (HasCompactSupport.of_compactSpace χ).image_of_continuousOn
    ((continuousOn_extChartAt (I := model) p).mono hs)
  have hKt : K ⊆ (extChartAt model p).target := by
    rintro z ⟨x,hx,rfl⟩
    exact (extChartAt model p).map_source (hs hx)
  obtain ⟨A,B,hA,hB,hframe⟩ := exists_chart_frame_opNorm_bounds g p K hK hKt
  obtain ⟨D,hD⟩ := (isCompact_range χ.contMDiff.continuous.norm).bddAbove
  let C := max D 0
  have hC : 0 ≤ C := le_max_right _ _
  refine ⟨C * B * A, by positivity, ?_⟩
  intro U x
  by_cases hx : x ∈ tsupport (χ : M → ℝ)
  · have htarget := (extChartAt model p).map_source (hs hx)
    have hfr := hframe (extChartAt model p x) ⟨x,hx,rfl⟩
    rw [(extChartAt model p).left_inv (hs hx)] at hfr
    rw [massField, norm_smul]
    have hnorm := coordM_norm_le g p U (hs hx)
    calc
      _ ≤ C * (B * A * Real.sqrt (tracefreeMassIntegrand g U U x)) := by
        apply mul_le_mul ((hD (mem_range_self x)).trans (le_max_left _ _))
          (hnorm.trans ?_) (norm_nonneg _) hC
        gcongr
        · exact hfr.2
        · exact hfr.1
      _ = _ := by ring
  · have hz : χ x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hx).self_of_nhds
    have hfzero : massField g p χ U x = 0 := by
      change (χ x : ℝ) • coordM p U.1 x = 0
      rw [hz]
      exact zero_smul ℝ (coordM p U.1 x)
    rw [hfzero, norm_zero]
    positivity

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] in
private theorem massLocal_memLp (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source) (U : TracefreeSmooth g) :
    MemLp (massLocal g p χ U) 2 (volume : Measure Plane) :=
  (massLocal_regular g p χ hs U).1.continuous.memLp_of_hasCompactSupport
    (massLocal_regular g p χ hs U).2.1

private def derivativeCoordM (g : SmoothMetric M) (p : M) (U : TracefreeSmooth g) (x : M) :
    Plane →L[ℝ] (Plane →L[ℝ] Plane) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  exact ∑ k : Fin 2, (EuclideanSpace.proj k).smulRight
    (coordM p (fun y ↦ endomorphismDerivative U.1 y (coordinateFrame p k y)) x)

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private lemma derivativeCoordM_apply (g : SmoothMetric M) (p : M) (U : TracefreeSmooth g)
    (x : M) (v w : Plane) :
    letI _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
    derivativeCoordM g p U x v w = τ.continuousLinearMapAt ℝ x
      (endomorphismDerivative U.1 x (τ.symmL ℝ x v) (τ.symmL ℝ x w)) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  have hrepr : v = ∑ k : Fin 2, v k • EuclideanSpace.single k 1 := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr v).symm
  have h := congrArg (fun a : Plane ↦ τ.continuousLinearMapAt ℝ x
    (endomorphismDerivative U.1 x (τ.symmL ℝ x a) (τ.symmL ℝ x w))) hrepr
  simp only [map_sum, map_smul, sum_apply, smul_apply] at h
  change derivativeCoordM g p U x v w = _
  simp only [derivativeCoordM, sum_apply, smulRight_apply,
    smul_apply, coordM, inCoordinates, comp_apply, coordinateFrame]
  simpa only [τ, EuclideanSpace.proj, PiLp.proj_apply] using h.symm

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private lemma derivativeCoordM_smoothOn (g : SmoothMetric M) (p : M) (U : TracefreeSmooth g) :
    ContMDiffOn model 𝓘(ℝ, Plane →L[ℝ] (Plane →L[ℝ] Plane)) ∞
      (derivativeCoordM g p U) (extChartAt model p).source := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  have h (k : Fin 2) : ContMDiffOn model 𝓘(ℝ, Plane →L[ℝ] Plane) ∞
      (coordM p (fun y ↦ endomorphismDerivative U.1 y (coordinateFrame p k y)))
      (extChartAt model p).source := by
    apply coordM_smoothOn
    intro x hx
    exact (endomorphismDerivative_hom_contMDiffAt U.1 (coordinateFrame p k)
      (U.1.contMDiff x) (coordinateFrame_contMDiffAt p k hx)).contMDiffWithinAt
  change ContMDiffOn model 𝓘(ℝ, Plane →L[ℝ] (Plane →L[ℝ] Plane)) ∞
    (fun x ↦ ∑ k : Fin 2, (EuclideanSpace.proj k).smulRight
      (coordM p (fun y ↦ endomorphismDerivative U.1 y (coordinateFrame p k y)) x)) _
  apply contMDiffOn_finsetSum
  intro k _
  have hL : ContMDiff 𝓘(ℝ, Plane →L[ℝ] Plane) 𝓘(ℝ, Plane →L[ℝ] (Plane →L[ℝ] Plane)) ∞
      (ContinuousLinearMap.smulRightL ℝ Plane (Plane →L[ℝ] Plane) (EuclideanSpace.proj k)) :=
    (ContinuousLinearMap.smulRightL ℝ Plane (Plane →L[ℝ] Plane) (EuclideanSpace.proj k)).contMDiff
  exact hL.comp_contMDiffOn (h k)

private def derivativeField (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (U : TracefreeSmooth g) : M → Plane →L[ℝ] (Plane →L[ℝ] Plane) :=
  fun x ↦ χ x • derivativeCoordM g p U x

private def derivativeLocal (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (U : TracefreeSmooth g) : Plane → Plane →L[ℝ] (Plane →L[ℝ] Plane) :=
  localize p (derivativeField g p χ U)

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private lemma derivativeField_smoothOn (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (U : TracefreeSmooth g) :
    ContMDiffOn model 𝓘(ℝ, Plane →L[ℝ] (Plane →L[ℝ] Plane)) ∞
      (derivativeField g p χ U) (extChartAt model p).source :=
  χ.contMDiff.contMDiffOn.smul (derivativeCoordM_smoothOn g p U)

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private lemma derivativeField_support (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (U : TracefreeSmooth g) : Function.support (derivativeField g p χ U) ⊆ tsupport (χ : M → ℝ) := by
  intro x hx
  apply subset_tsupport χ
  intro hz
  change (χ x : ℝ) • derivativeCoordM g p U x ≠ 0 at hx
  rw [hz] at hx
  exact hx (zero_smul ℝ (derivativeCoordM g p U x))

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] in
private lemma derivativeLocal_regular (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source) (U : TracefreeSmooth g) :
    ContDiff ℝ ∞ (derivativeLocal g p χ U) ∧ HasCompactSupport (derivativeLocal g p χ U) ∧
      tsupport (derivativeLocal g p χ U) ⊆ (extChartAt model p).target :=
  localize_smooth p χ (HasCompactSupport.of_compactSpace χ) hs (derivativeField g p χ U)
    (derivativeField_smoothOn g p χ U) (derivativeField_support g p χ U)

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private lemma derivativeCoordM_norm_le (g : SmoothMetric M) (p : M) (U : TracefreeSmooth g) (x : M) :
    letI _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
    ‖derivativeCoordM g p U x‖ ≤ ‖τ.continuousLinearMapAt ℝ x‖ * ‖τ.symmL ℝ x‖ ^ 2 *
      Real.sqrt (tracefreeDerivativeIntegrand g U U x) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  let D := endomorphismDerivative U.1 x
  let q := Real.sqrt (tracefreeDerivativeIntegrand g U U x)
  have hD (a b : TangentSpace model x) : ‖D a b‖ ≤ q * ‖a‖ * ‖b‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow]
    have hq : q ^ 2 = tracefreeDerivativeIntegrand g U U x :=
      Real.sq_sqrt (tracefreeIntegrand_nonneg g .derivative U x)
    rw [hq]
    simpa only [D, tracefreeDerivativeIntegrand, real_inner_self_eq_norm_sq] using
      hs_bilinear_apply_le (tracefreeBasis g x) D a b
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  rw [derivativeCoordM_apply]
  calc
    _ ≤ ‖τ.continuousLinearMapAt ℝ x‖ * ‖D (τ.symmL ℝ x v) (τ.symmL ℝ x w)‖ := le_opNorm _ _
    _ ≤ ‖τ.continuousLinearMapAt ℝ x‖ *
      (q * ‖τ.symmL ℝ x v‖ * ‖τ.symmL ℝ x w‖) :=
        mul_le_mul_of_nonneg_left (hD _ _) (ContinuousLinearMap.opNorm_nonneg _)
    _ ≤ ‖τ.continuousLinearMapAt ℝ x‖ *
      (q * (‖τ.symmL ℝ x‖ * ‖v‖) * (‖τ.symmL ℝ x‖ * ‖w‖)) := by
        gcongr
        · exact le_opNorm _ _
        · exact le_opNorm _ _
    _ = _ := by ring


omit [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] in
private lemma localize_tsupport {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : M) (χ : M → ℝ) (hs : tsupport χ ⊆ (extChartAt model p).source) (f : M → F)
    (hfs : Function.support f ⊆ tsupport χ) :
    tsupport (localize p f) ⊆ (extChartAt model p) '' tsupport χ := by
  have hK : IsCompact ((extChartAt model p) '' tsupport χ) :=
    (HasCompactSupport.of_compactSpace χ).image_of_continuousOn
      ((continuousOn_extChartAt (I := model) p).mono hs)
  apply closure_minimal _ hK.isClosed
  intro z hz
  by_cases ht : z ∈ (extChartAt model p).target
  · have hn : f ((extChartAt model p).symm z) ≠ 0 := by
      change localize p f z ≠ 0 at hz
      simpa only [localize_on p f ht] using hz
    exact ⟨(extChartAt model p).symm z, hfs hn, (extChartAt model p).right_inv ht⟩
  · exact False.elim (hz (localize_off p f ht))

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] in
private lemma derivativeLocal_memLp (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source) (U : TracefreeSmooth g) :
    MemLp (derivativeLocal g p χ U) 2 (volume : Measure Plane) :=
  (derivativeLocal_regular g p χ hs U).1.continuous.memLp_of_hasCompactSupport
    (derivativeLocal_regular g p χ hs U).2.1

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] in
private lemma derivativeField_bound (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (U : TracefreeSmooth g) (x : M),
      ‖derivativeField g p χ U x‖ ≤ B * Real.sqrt (tracefreeDerivativeIntegrand g U U x) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let K := (extChartAt model p) '' tsupport (χ : M → ℝ)
  have hK : IsCompact K := (HasCompactSupport.of_compactSpace χ).image_of_continuousOn
    ((continuousOn_extChartAt (I := model) p).mono hs)
  have hKt : K ⊆ (extChartAt model p).target := by
    rintro z ⟨x, hx, rfl⟩
    exact (extChartAt model p).map_source (hs hx)
  obtain ⟨A, B, hA, hB, hframe⟩ := exists_chart_frame_opNorm_bounds g p K hK hKt
  obtain ⟨D, hD⟩ := (isCompact_range χ.contMDiff.continuous.norm).bddAbove
  let C := max D 0
  have hC : 0 ≤ C := le_max_right _ _
  refine ⟨C * B * A ^ 2, by positivity, ?_⟩
  intro U x
  by_cases hx : x ∈ tsupport (χ : M → ℝ)
  · have hfr := hframe (extChartAt model p x) ⟨x, hx, rfl⟩
    rw [(extChartAt model p).left_inv (hs hx)] at hfr
    rw [derivativeField, norm_smul]
    have hnorm := derivativeCoordM_norm_le g p U x
    calc
      _ ≤ C * (B * A ^ 2 * Real.sqrt (tracefreeDerivativeIntegrand g U U x)) := by
        apply mul_le_mul ((hD (mem_range_self x)).trans (le_max_left _ _))
          (hnorm.trans ?_) (norm_nonneg _) hC
        gcongr
        · exact hfr.2
        · exact hfr.1
      _ = _ := by ring
  · have hz : χ x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hx).self_of_nhds
    have hfzero : derivativeField g p χ U x = 0 := by
      change (χ x : ℝ) • derivativeCoordM g p U x = 0
      rw [hz]
      exact zero_smul ℝ _
    rw [hfzero, norm_zero]
    positivity

/-- Actual compact chart raw mass value, totalized by zero off the true target. -/
def tracefreeMassChartRaw (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (U : TracefreeSmooth g) : Plane → (Plane →L[ℝ] Plane) := massLocal g p χ U

/-- Actual compact chart raw LC derivative, direction first and tensor input second. -/
def tracefreeDerivativeChartRaw (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (U : TracefreeSmooth g) : Plane → (Plane →L[ℝ] (Plane →L[ℝ] Plane)) :=
  derivativeLocal g p χ U

/-- The exact cutoff/Christoffel correction, not part of the LC derivative. -/
def tracefreeMassChartCorrectionRaw (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (U : TracefreeSmooth g) : Plane → (Plane →L[ℝ] (Plane →L[ℝ] Plane)) :=
  fderiv ℝ (tracefreeMassChartRaw g p χ U) - tracefreeDerivativeChartRaw g p χ U

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] in
lemma tracefreeMassChartRaw_contDiff (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source) (U : TracefreeSmooth g) :
    ContDiff ℝ ∞ (tracefreeMassChartRaw g p χ U) := (massLocal_regular g p χ hs U).1

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] in
lemma tracefreeDerivativeChartRaw_contDiff (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source) (U : TracefreeSmooth g) :
    ContDiff ℝ ∞ (tracefreeDerivativeChartRaw g p χ U) := (derivativeLocal_regular g p χ hs U).1

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] in
lemma tracefreeMassChartRaw_hasCompactSupport (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source) (U : TracefreeSmooth g) :
    HasCompactSupport (tracefreeMassChartRaw g p χ U) := (massLocal_regular g p χ hs U).2.1

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] in
lemma tracefreeDerivativeChartRaw_hasCompactSupport (g : SmoothMetric M) (p : M)
    (χ : C^∞⟮model, M; ℝ⟯) (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (U : TracefreeSmooth g) : HasCompactSupport (tracefreeDerivativeChartRaw g p χ U) :=
  (derivativeLocal_regular g p χ hs U).2.1

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] in
lemma tracefreeMassChartRaw_tsupport_subset (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source) (U : TracefreeSmooth g) :
    tsupport (tracefreeMassChartRaw g p χ U) ⊆ (extChartAt model p) '' tsupport (χ : M → ℝ) :=
  localize_tsupport p χ hs _ (massField_support g p χ U)

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] in
lemma tracefreeDerivativeChartRaw_tsupport_subset (g : SmoothMetric M) (p : M)
    (χ : C^∞⟮model, M; ℝ⟯) (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (U : TracefreeSmooth g) : tsupport (tracefreeDerivativeChartRaw g p χ U) ⊆
      (extChartAt model p) '' tsupport (χ : M → ℝ) :=
  localize_tsupport p χ hs _ (derivativeField_support g p χ U)

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] in
lemma tracefreeMassChartRaw_memLp (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source) (U : TracefreeSmooth g) :
    MemLp (tracefreeMassChartRaw g p χ U) 2 (volume : Measure Plane) := massLocal_memLp g p χ hs U

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] in
lemma tracefreeDerivativeChartRaw_memLp (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source) (U : TracefreeSmooth g) :
    MemLp (tracefreeDerivativeChartRaw g p χ U) 2 (volume : Measure Plane) := derivativeLocal_memLp g p χ hs U

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
lemma tracefreeMassChartRaw_on_target (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (U : TracefreeSmooth g) {z : Plane} (hz : z ∈ (extChartAt model p).target) :
    tracefreeMassChartRaw g p χ U z = χ ((extChartAt model p).symm z) •
      endomorphismCoordinate p U.1 z := localize_on p _ hz

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
lemma tracefreeMassChartRaw_off_target (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (U : TracefreeSmooth g) {z : Plane} (hz : z ∉ (extChartAt model p).target) :
    tracefreeMassChartRaw g p χ U z = 0 := localize_off p _ hz

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
lemma tracefreeDerivativeChartRaw_off_target (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (U : TracefreeSmooth g) {z : Plane} (hz : z ∉ (extChartAt model p).target) :
    tracefreeDerivativeChartRaw g p χ U z = 0 := localize_off p _ hz

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
lemma tracefreeMassChartRaw_on_source (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (U : TracefreeSmooth g) {x : M} (hx : x ∈ (extChartAt model p).source) :
    tracefreeMassChartRaw g p χ U (extChartAt model p x) = χ x •
      inCoordinates Plane (TangentSpace model : M → Type _) Plane
        (TangentSpace model : M → Type _) p x p x (U.1 x) := by
  rw [tracefreeMassChartRaw_on_target g p χ U ((extChartAt model p).map_source hx)]
  change χ ((extChartAt model p).symm (extChartAt model p x)) •
    inCoordinates Plane (TangentSpace model : M → Type _) Plane
      (TangentSpace model : M → Type _) p ((extChartAt model p).symm (extChartAt model p x))
      p ((extChartAt model p).symm (extChartAt model p x))
      (U.1 ((extChartAt model p).symm (extChartAt model p x))) = _
  rw [(extChartAt model p).left_inv hx]

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
lemma tracefreeDerivativeChartRaw_on_target (g : SmoothMetric M) (p : M)
    (χ : C^∞⟮model, M; ℝ⟯) (U : TracefreeSmooth g)
    {z : Plane} (hz : z ∈ (extChartAt model p).target) (v w : Plane) :
    letI _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
    let x := (extChartAt model p).symm z
    tracefreeDerivativeChartRaw g p χ U z v w = χ x • τ.continuousLinearMapAt ℝ x
      (endomorphismDerivative U.1 x (τ.symmL ℝ x v) (τ.symmL ℝ x w)) := by
  change localize p (derivativeField g p χ U) z v w = _
  rw [localize_on p _ hz]
  simp only [derivativeField, smul_apply, derivativeCoordM_apply]

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
lemma tracefreeDerivativeChartRaw_on_source (g : SmoothMetric M) (p : M)
    (χ : C^∞⟮model, M; ℝ⟯) (U : TracefreeSmooth g)
    {x : M} (hx : x ∈ (extChartAt model p).source) (v w : Plane) :
    letI _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
    tracefreeDerivativeChartRaw g p χ U (extChartAt model p x) v w = χ x •
      τ.continuousLinearMapAt ℝ x
        (endomorphismDerivative U.1 x (τ.symmL ℝ x v) (τ.symmL ℝ x w)) := by
  have h := tracefreeDerivativeChartRaw_on_target g p χ U ((extChartAt model p).map_source hx) v w
  dsimp only at h ⊢
  rw [(extChartAt model p).left_inv hx] at h
  exact h


omit [MeasurableSpace M] [BorelSpace M] [T2Space M] in
lemma tracefreeMassChartCorrectionRaw_contDiff (g : SmoothMetric M) (p : M)
    (χ : C^∞⟮model, M; ℝ⟯) (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (U : TracefreeSmooth g) : ContDiff ℝ ∞ (tracefreeMassChartCorrectionRaw g p χ U) :=
  ((tracefreeMassChartRaw_contDiff g p χ hs U).fderiv_right (by simp)).sub
    (tracefreeDerivativeChartRaw_contDiff g p χ hs U)

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] in
lemma tracefreeMassChartCorrectionRaw_hasCompactSupport (g : SmoothMetric M) (p : M)
    (χ : C^∞⟮model, M; ℝ⟯) (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (U : TracefreeSmooth g) : HasCompactSupport (tracefreeMassChartCorrectionRaw g p χ U) :=
  ((tracefreeMassChartRaw_hasCompactSupport g p χ hs U).fderiv ℝ).sub
    (tracefreeDerivativeChartRaw_hasCompactSupport g p χ hs U)

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] in
lemma tracefreeMassChartCorrectionRaw_tsupport_subset (g : SmoothMetric M) (p : M)
    (χ : C^∞⟮model, M; ℝ⟯) (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (U : TracefreeSmooth g) : tsupport (tracefreeMassChartCorrectionRaw g p χ U) ⊆
      (extChartAt model p) '' tsupport (χ : M → ℝ) := by
  exact (tsupport_sub _ _).trans (union_subset
    ((tsupport_fderiv_subset ℝ).trans (tracefreeMassChartRaw_tsupport_subset g p χ hs U))
    (tracefreeDerivativeChartRaw_tsupport_subset g p χ hs U))

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] in
lemma tracefreeMassChartCorrectionRaw_memLp (g : SmoothMetric M) (p : M)
    (χ : C^∞⟮model, M; ℝ⟯) (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (U : TracefreeSmooth g) : MemLp (tracefreeMassChartCorrectionRaw g p χ U) 2 (volume : Measure Plane) :=
  (tracefreeMassChartCorrectionRaw_contDiff g p χ hs U).continuous.memLp_of_hasCompactSupport
    (tracefreeMassChartCorrectionRaw_hasCompactSupport g p χ hs U)

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
lemma tracefreeChartRaw_fderiv (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (U : TracefreeSmooth g) : fderiv ℝ (tracefreeMassChartRaw g p χ U) =
      tracefreeDerivativeChartRaw g p χ U + tracefreeMassChartCorrectionRaw g p χ U := by
  funext z
  change fderiv ℝ (tracefreeMassChartRaw g p χ U) z =
    tracefreeDerivativeChartRaw g p χ U z +
      (fderiv ℝ (tracefreeMassChartRaw g p χ U) z - tracefreeDerivativeChartRaw g p χ U z)
  abel

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] in
lemma tracefreeMassChartCorrectionRaw_on_target (g : SmoothMetric M) (p : M)
    (χ : C^∞⟮model, M; ℝ⟯) (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (U : TracefreeSmooth g) {z : Plane} (hz : z ∈ (extChartAt model p).target) (v : Plane) :
    tracefreeMassChartCorrectionRaw g p χ U z v =
      (fderiv ℝ (chartScalarLocalization p χ) z v) • endomorphismCoordinate p U.1 z -
        (chartScalarLocalization p χ z) • ((endomorphismConnectionCoordinate g p z v).comp
          (endomorphismCoordinate p U.1 z)) +
        (chartScalarLocalization p χ z) • ((endomorphismCoordinate p U.1 z).comp
          (endomorphismConnectionCoordinate g p z v)) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  let x := (extChartAt model p).symm z
  have hcut := (contDiff_hasCompactSupport_chartScalarLocalization p χ χ.contMDiff
    (HasCompactSupport.of_compactSpace _) hs).1
  have hUd := U.1.contMDiff.mdifferentiable (by simp)
  have heq : tracefreeMassChartRaw g p χ U =ᶠ[𝓝 z]
      fun t ↦ chartScalarLocalization p χ t • endomorphismCoordinate p U.1 t := by
    filter_upwards [(isOpen_extChartAt_target (I := model) p).mem_nhds hz] with t ht
    rw [tracefreeMassChartRaw_on_target g p χ U ht]
    have hlocal : chartScalarLocalization p χ t = χ ((extChartAt model p).symm t) :=
      localize_on p χ ht
    rw [hlocal]
  have hendo : DifferentiableAt ℝ (endomorphismCoordinate p U.1) z :=
    ((endomorphismCoordinate_contDiffOn p U.1 U.1.contMDiff).contDiffAt
      ((isOpen_extChartAt_target (I := model) p).mem_nhds hz)).differentiableAt (by simp)
  have hN : tracefreeDerivativeChartRaw g p χ U z v = χ x •
      coordM p (fun y ↦ endomorphismDerivative U.1 y (τ.symmL ℝ y v)) x := by
    apply ContinuousLinearMap.ext
    intro w
    exact tracefreeDerivativeChartRaw_on_target g p χ U hz v w
  have hlocal : chartScalarLocalization p χ z = χ x := localize_on p χ hz
  change fderiv ℝ (tracefreeMassChartRaw g p χ U) z v -
    tracefreeDerivativeChartRaw g p χ U z v = _
  rw [heq.fderiv_eq, fderiv_fun_smul (hcut.differentiable (by simp) z) hendo,
    add_apply, smul_apply, smulRight_apply,
    fderiv_endomorphismCoordinate g p U.1 hz (hUd x) v, hN, hlocal]
  simp only [coordM]
  module


omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private lemma raw_connection_continuousOn (g : SmoothMetric M) (p : M) :
    ContinuousOn (endomorphismConnectionCoordinate g p) (extChartAt model p).target := by
  let S := (extChartAt model p).target
  have hmetric (i j : Fin 2) : ContDiffOn ℝ ∞ (metricComponent g p i j) S :=
    metricComponent_contDiffOn g p i j
  have hD : ContinuousOn (fun z ↦ Matrix.det (fun i j : Fin 2 ↦ metricComponent g p i j z)) S := by
    have heq : (fun z ↦ Matrix.det (fun i j : Fin 2 ↦ metricComponent g p i j z)) =
        fun z ↦ metricComponent g p 0 0 z * metricComponent g p 1 1 z -
          metricComponent g p 0 1 z * metricComponent g p 1 0 z := by
      funext z
      exact Matrix.det_fin_two _
    rw [heq]
    exact ((hmetric 0 0).continuousOn.mul (hmetric 1 1).continuousOn).sub
      ((hmetric 0 1).continuousOn.mul (hmetric 1 0).continuousOn)
  have hDi := hD.inv₀ (fun z hz ↦ (metricComponent_posDef g p hz).det_pos.ne')
  have hinv (k l : Fin 2) : ContinuousOn (fun z ↦ coordinateMetricInverse g p z k l) S := by
    fin_cases k <;> fin_cases l
    · change ContinuousOn (fun z ↦ _ * metricComponent g p 1 1 z) S
      exact hDi.mul (hmetric 1 1).continuousOn
    · change ContinuousOn (fun z ↦ _ * -metricComponent g p 0 1 z) S
      exact hDi.mul (hmetric 0 1).continuousOn.neg
    · change ContinuousOn (fun z ↦ _ * -metricComponent g p 1 0 z) S
      exact hDi.mul (hmetric 1 0).continuousOn.neg
    · change ContinuousOn (fun z ↦ _ * metricComponent g p 0 0 z) S
      exact hDi.mul (hmetric 0 0).continuousOn
  have hpartial (i j k : Fin 2) : ContinuousOn
      (fun z ↦ coordinatePartial (metricComponent g p i j) z k) S := by
    have hd : ContDiffOn ℝ ∞ (fderiv ℝ (metricComponent g p i j)) S :=
      (hmetric i j).fderiv_of_isOpen (isOpen_extChartAt_target p) (by simp)
    exact hd.continuousOn.clm_apply continuousOn_const
  have hΓ (k i j : Fin 2) : ContinuousOn (fun z ↦ coordinateChristoffel g p z k i j) S := by
    exact continuousOn_const.mul (continuousOn_finsetSum _ fun l _ ↦
      (hinv k l).mul (((hpartial j l i).add (hpartial i l j)).sub (hpartial i j l)))
  apply continuousOn_finsetSum
  intro i _
  apply (ContinuousLinearMap.smulRightL ℝ Plane (Plane →L[ℝ] Plane)
    (EuclideanSpace.proj i)).continuous.comp_continuousOn
  apply continuousOn_finsetSum
  intro j _
  apply (ContinuousLinearMap.smulRightL ℝ Plane Plane
    (EuclideanSpace.proj j)).continuous.comp_continuousOn
  exact continuousOn_finsetSum _ fun k _ ↦ (hΓ k i j).smul continuousOn_const

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] in
private lemma raw_correction_opNorm (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source) (U : TracefreeSmooth g)
    {z : Plane} (hz : z ∈ (extChartAt model p).target) :
    ‖tracefreeMassChartCorrectionRaw g p χ U z‖ ≤
      (‖fderiv ℝ (chartScalarLocalization p χ) z‖ +
        2 * ‖chartScalarLocalization p χ z‖ * ‖endomorphismConnectionCoordinate g p z‖) *
        ‖endomorphismCoordinate p U.1 z‖ := by
  let a := fderiv ℝ (chartScalarLocalization p χ) z
  let c := chartScalarLocalization p χ z
  let G := endomorphismConnectionCoordinate g p z
  let C := endomorphismCoordinate p U.1 z
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [tracefreeMassChartCorrectionRaw_on_target g p χ hs U hz v]
  calc
    _ ≤ ‖a v • C‖ + ‖c • ((G v).comp C)‖ + ‖c • (C.comp (G v))‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ (‖a‖ * ‖v‖) * ‖C‖ + ‖c‖ * ((‖G‖ * ‖v‖) * ‖C‖) +
        ‖c‖ * (‖C‖ * (‖G‖ * ‖v‖)) := by
      simp only [norm_smul]
      gcongr
      · exact le_opNorm _ _
      · exact (opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right (le_opNorm _ _) (norm_nonneg _))
      · exact (opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (le_opNorm _ _) (norm_nonneg _))
    _ = _ := by dsimp only [a, c, G, C]; ring

private def rawSource {F : Type*} [Zero F] (p : M) (Q : Plane → F) : M → F :=
  by
    classical
    exact fun x ↦ if x ∈ (extChartAt model p).source then Q (extChartAt model p x) else 0

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private lemma rawSource_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : M) (Q : Plane → F) (hQ : ContDiff ℝ ∞ Q) :
    ContMDiffOn model 𝓘(ℝ, F) ∞ (rawSource p Q) (extChartAt model p).source := by
  have he : ContMDiffOn model 𝓘(ℝ, Plane) ∞ (extChartAt model p)
      (extChartAt model p).source := by
    simpa only [extChartAt_source] using (contMDiffOn_extChartAt (I := model) (n := ∞) (x := p))
  have h := (contMDiff_iff_contDiff.mpr hQ).comp_contMDiffOn he
  intro x hx
  apply ContMDiffAt.contMDiffWithinAt
  apply (h.contMDiffAt ((isOpen_extChartAt_source p).mem_nhds hx)).congr_of_eventuallyEq
  filter_upwards [(isOpen_extChartAt_source p).mem_nhds hx] with y hy
  exact ite_eq_left hy

omit [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private lemma rawSource_support {F : Type*} [Zero F] (p : M) (χ : M → ℝ)
    (hs : tsupport χ ⊆ (extChartAt model p).source) (Q : Plane → F)
    (hQ : tsupport Q ⊆ (extChartAt model p) '' tsupport χ) :
    Function.support (rawSource p Q) ⊆ tsupport χ := by
  intro x hx
  change rawSource p Q x ≠ 0 at hx
  by_cases hsx : x ∈ (extChartAt model p).source
  · have hn : Q (extChartAt model p x) ≠ 0 := by simpa only [rawSource, ite_eq_left hsx] using hx
    obtain ⟨y, hy, heq⟩ := hQ (subset_tsupport Q hn)
    have : y = x := (extChartAt model p).injOn (hs hy) hsx heq
    simpa only [this] using hy
  · exact False.elim (hx (by simp only [rawSource, ite_eq_right hsx]))

omit [IsManifold model ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private lemma localize_rawSource {F : Type*} [Zero F] (p : M) (χ : M → ℝ)
    (hs : tsupport χ ⊆ (extChartAt model p).source) (Q : Plane → F)
    (hQ : tsupport Q ⊆ (extChartAt model p) '' tsupport χ) : localize p (rawSource p Q) = Q := by
  funext z
  by_cases hz : z ∈ (extChartAt model p).target
  · rw [localize_on p _ hz]
    simp only [rawSource, ite_eq_left ((extChartAt model p).map_target hz), (extChartAt model p).right_inv hz]
  · rw [localize_off p _ hz]
    symm
    apply notMem_tsupport_iff_eventuallyEq.mp ?_ |>.self_of_nhds
    intro hmem
    obtain ⟨x, hx, rfl⟩ := hQ hmem
    exact hz ((extChartAt model p).map_source (hs hx))

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private lemma rawSource_norm_bound (g : SmoothMetric M) (p : M) (part : TracefreePairingPart)
    (U : TracefreeSmooth g) {F : Type} [NormedAddCommGroup F] (Q : Plane → F)
    {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ x ∈ (extChartAt model p).source,
      ‖Q (extChartAt model p x)‖ ≤ B * Real.sqrt (tracefreeIntegrand g part U U x)) :
    ∀ x, ‖rawSource p Q x‖ ≤ B * Real.sqrt (tracefreeIntegrand g part U U x) := by
  intro x
  by_cases hx : x ∈ (extChartAt model p).source
  · simpa only [rawSource, ite_eq_left hx] using hbound x hx
  · simp only [rawSource, ite_eq_right hx, norm_zero]
    positivity


omit [MeasurableSpace M] [BorelSpace M] [T2Space M] in
private lemma raw_correction_bound (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (U : TracefreeSmooth g) (x : M),
      x ∈ (extChartAt model p).source →
      ‖tracefreeMassChartCorrectionRaw g p χ U (extChartAt model p x)‖ ≤
        B * Real.sqrt (tracefreeMassIntegrand g U U x) := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let K := (extChartAt model p) '' tsupport (χ : M → ℝ)
  have hK : IsCompact K := (HasCompactSupport.of_compactSpace χ).image_of_continuousOn
    ((continuousOn_extChartAt (I := model) p).mono hs)
  have hKt : K ⊆ (extChartAt model p).target := by
    rintro z ⟨x, hx, rfl⟩
    exact (extChartAt model p).map_source (hs hx)
  let H : Plane → ℝ := fun z ↦ ‖fderiv ℝ (chartScalarLocalization p χ) z‖ +
    2 * ‖chartScalarLocalization p χ z‖ * ‖endomorphismConnectionCoordinate g p z‖
  have hcut := (contDiff_hasCompactSupport_chartScalarLocalization p χ χ.contMDiff
    (HasCompactSupport.of_compactSpace _) hs).1
  have hd : ContDiff ℝ ∞ (fderiv ℝ (chartScalarLocalization p χ)) := hcut.fderiv_right (by simp)
  have hH : ContinuousOn H (extChartAt model p).target :=
    hd.continuous.norm.continuousOn.add
      ((continuousOn_const.mul hcut.continuous.norm.continuousOn).mul
        (raw_connection_continuousOn g p).norm)
  obtain ⟨D, hD⟩ := (hK.image_of_continuousOn (hH.mono hKt)).bddAbove
  let E := max D 0
  have hE : 0 ≤ E := le_max_right _ _
  obtain ⟨A, B, hA, hB, hframe⟩ := exists_chart_frame_opNorm_bounds g p K hK hKt
  refine ⟨E * B * A, by positivity, ?_⟩
  intro U x hsource
  by_cases hx : x ∈ tsupport (χ : M → ℝ)
  · have hfr := hframe (extChartAt model p x) ⟨x, hx, rfl⟩
    rw [(extChartAt model p).left_inv hsource] at hfr
    have hcoeff : H (extChartAt model p x) ≤ E :=
      (hD ⟨extChartAt model p x, ⟨x, hx, rfl⟩, rfl⟩).trans (le_max_left _ _)
    have hcoord : endomorphismCoordinate p U.1 (extChartAt model p x) = coordM p U.1 x := by
      change coordM p U.1 ((extChartAt model p).symm (extChartAt model p x)) = _
      rw [(extChartAt model p).left_inv hsource]
    have hnorm : ‖endomorphismCoordinate p U.1 (extChartAt model p x)‖ ≤
        B * A * Real.sqrt (tracefreeMassIntegrand g U U x) := by
      rw [hcoord]
      apply (coordM_norm_le g p U hsource).trans
      gcongr
      · exact hfr.2
      · exact hfr.1
    calc
      _ ≤ H (extChartAt model p x) * ‖endomorphismCoordinate p U.1 (extChartAt model p x)‖ :=
        raw_correction_opNorm g p χ hs U ((extChartAt model p).map_source hsource)
      _ ≤ E * (B * A * Real.sqrt (tracefreeMassIntegrand g U U x)) :=
        mul_le_mul hcoeff hnorm (norm_nonneg _) hE
      _ = _ := by ring
  · have hz : tracefreeMassChartCorrectionRaw g p χ U (extChartAt model p x) = 0 := by
      apply notMem_tsupport_iff_eventuallyEq.mp ?_ |>.self_of_nhds
      intro hmem
      obtain ⟨y, hy, heq⟩ := tracefreeMassChartCorrectionRaw_tsupport_subset g p χ hs U hmem
      have hyx := (extChartAt model p).injOn (hs hy) hsource heq
      exact hx (hyx ▸ hy)
    rw [hz, norm_zero]
    positivity

private lemma raw_transfer_bound (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (part : TracefreePairingPart) (U : TracefreeSmooth g) (Q : Plane → F),
      ContDiff ℝ ∞ Q → tsupport Q ⊆ (extChartAt model p) '' tsupport (χ : M → ℝ) →
      ∀ B : ℝ, 0 ≤ B →
      (∀ x ∈ (extChartAt model p).source,
        ‖Q (extChartAt model p x)‖ ≤ B * Real.sqrt (tracefreeIntegrand g part U U x)) →
      eLpNorm Q 2 volume ≤ ENNReal.ofReal (C * B) *
        ENNReal.ofReal ‖(tracefreeSmoothPartEquiv g part).symm U‖ := by
  obtain ⟨C, hC, hcompare⟩ := localize_eLpNorm_bound g p χ hs
  refine ⟨C, hC, ?_⟩
  intro F _ _ part U Q hQ hQs B hB hbound
  let f := rawSource p Q
  have hf := rawSource_smooth p Q hQ
  have hfs := rawSource_support p χ hs Q hQs
  have hm : MemLp (fun x ↦ ‖f x‖) 2 (riemannianVolume g) :=
    (supported_continuous p χ hs f hf hfs).norm.memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmajor : eLpNorm (fun x ↦ ‖f x‖) 2 (riemannianVolume g) ≤
      ENNReal.ofReal B * ENNReal.ofReal ‖(tracefreeSmoothPartEquiv g part).symm U‖ := by
    have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (g := fun x ↦ Real.sqrt (tracefreeIntegrand g part U U x)) (c := B)
      hm.aestronglyMeasurable (Eventually.of_forall fun x ↦ by
        simpa only [norm_norm, Real.norm_eq_abs, abs_norm,
          abs_of_nonneg (Real.sqrt_nonneg _)] using rawSource_norm_bound g p part U Q hB hbound x) 2
    rw [eLpNorm_sqrt_tracefreeIntegrand g part U] at h
    exact h
  have hl := (hcompare f hf hfs).trans (mul_le_mul_right hmajor _)
  rw [localize_rawSource p χ hs Q hQs, ← mul_assoc, ← ENNReal.ofReal_mul hC.le] at hl
  exact hl


/-- Uniform native-L2 estimates for the three actual chart raw fields, with the
coefficient chosen before the smooth tensor and the original geometric seminorms. -/
lemma tracefreeChartRaw_estimates (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ U : TracefreeSmooth g,
      eLpNorm (tracefreeMassChartRaw g p χ U) 2 volume ≤
        ENNReal.ofReal B * ENNReal.ofReal ‖(tracefreeSmoothPartEquiv g .mass).symm U‖ ∧
      eLpNorm (tracefreeDerivativeChartRaw g p χ U) 2 volume ≤
        ENNReal.ofReal B * ENNReal.ofReal ‖(tracefreeSmoothPartEquiv g .derivative).symm U‖ ∧
      eLpNorm (tracefreeMassChartCorrectionRaw g p χ U) 2 volume ≤
        ENNReal.ofReal B * ENNReal.ofReal ‖(tracefreeSmoothPartEquiv g .mass).symm U‖ := by
  obtain ⟨C, hC, htransfer⟩ := raw_transfer_bound g p χ hs
  obtain ⟨Bm, hBm, hmass⟩ := massField_bound g p χ hs
  obtain ⟨Bn, hBn, hderiv⟩ := derivativeField_bound g p χ hs
  obtain ⟨Br, hBr, hcorrection⟩ := raw_correction_bound g p χ hs
  let D := C * (Bm + Bn + Br)
  have hD : 0 ≤ D := by positivity
  have hmD : C * Bm ≤ D := by dsimp only [D]; exact mul_le_mul_of_nonneg_left (by linarith) hC.le
  have hnD : C * Bn ≤ D := by dsimp only [D]; exact mul_le_mul_of_nonneg_left (by linarith) hC.le
  have hrD : C * Br ≤ D := by dsimp only [D]; exact mul_le_mul_of_nonneg_left (by linarith) hC.le
  refine ⟨D, hD, fun U ↦ ⟨?_, ?_, ?_⟩⟩
  · have h := htransfer .mass U (tracefreeMassChartRaw g p χ U)
      (tracefreeMassChartRaw_contDiff g p χ hs U)
      (tracefreeMassChartRaw_tsupport_subset g p χ hs U) Bm hBm ?_
    · exact h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hmD) _)
    · intro x hx
      rw [tracefreeMassChartRaw_on_source g p χ U hx]
      exact hmass U x
  · have h := htransfer .derivative U (tracefreeDerivativeChartRaw g p χ U)
      (tracefreeDerivativeChartRaw_contDiff g p χ hs U)
      (tracefreeDerivativeChartRaw_tsupport_subset g p χ hs U) Bn hBn ?_
    · exact h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hnD) _)
    · intro x hx
      change ‖localize p (derivativeField g p χ U) (extChartAt model p x)‖ ≤ _
      rw [localize_on p _ ((extChartAt model p).map_source hx), (extChartAt model p).left_inv hx]
      exact hderiv U x
  · exact (htransfer .mass U (tracefreeMassChartCorrectionRaw g p χ U)
      (tracefreeMassChartCorrectionRaw_contDiff g p χ hs U)
      (tracefreeMassChartCorrectionRaw_tsupport_subset g p χ hs U) Br hBr (hcorrection U)).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal hrD) _)

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
lemma tracefreeMassChartRaw_add (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (U V : TracefreeSmooth g) : tracefreeMassChartRaw g p χ (U + V) =
      tracefreeMassChartRaw g p χ U + tracefreeMassChartRaw g p χ V := massLocal_add g p χ U V

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
lemma tracefreeMassChartRaw_smul (g : SmoothMetric M) (p : M) (χ : C^∞⟮model, M; ℝ⟯)
    (c : ℝ) (U : TracefreeSmooth g) : tracefreeMassChartRaw g p χ (c • U) =
      c • tracefreeMassChartRaw g p χ U := massLocal_smul g p χ c U

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] in
lemma tracefreeMassChartCorrectionRaw_off_target (g : SmoothMetric M) (p : M)
    (χ : C^∞⟮model, M; ℝ⟯) (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (U : TracefreeSmooth g) {z : Plane} (hz : z ∉ (extChartAt model p).target) :
    tracefreeMassChartCorrectionRaw g p χ U z = 0 := by
  apply notMem_tsupport_iff_eventuallyEq.mp ?_ |>.self_of_nhds
  intro hmem
  obtain ⟨x, hx, rfl⟩ := tracefreeMassChartCorrectionRaw_tsupport_subset g p χ hs U hmem
  exact hz ((extChartAt model p).map_source (hs hx))

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] in
lemma tracefreeMassChartCorrectionRaw_add (g : SmoothMetric M) (p : M)
    (χ : C^∞⟮model, M; ℝ⟯) (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (U V : TracefreeSmooth g) : tracefreeMassChartCorrectionRaw g p χ (U + V) =
      tracefreeMassChartCorrectionRaw g p χ U + tracefreeMassChartCorrectionRaw g p χ V := by
  funext z
  by_cases hz : z ∈ (extChartAt model p).target
  · apply ContinuousLinearMap.ext
    intro v
    simp only [Pi.add_apply, add_apply, tracefreeMassChartCorrectionRaw_on_target g p χ hs _ hz v]
    have hUV : ((U + V).1 : ∀ x, TangentSpace model x →L[ℝ] TangentSpace model x) = U.1 + V.1 := rfl
    rw [hUV, endomorphismCoordinate_add]
    simp only [Pi.add_apply, smul_add, comp_add, add_comp]
    module
  · simp only [Pi.add_apply, tracefreeMassChartCorrectionRaw_off_target g p χ hs _ hz, add_zero]

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] in
lemma tracefreeMassChartCorrectionRaw_smul (g : SmoothMetric M) (p : M)
    (χ : C^∞⟮model, M; ℝ⟯) (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (c : ℝ) (U : TracefreeSmooth g) : tracefreeMassChartCorrectionRaw g p χ (c • U) =
      c • tracefreeMassChartCorrectionRaw g p χ U := by
  funext z
  by_cases hz : z ∈ (extChartAt model p).target
  · apply ContinuousLinearMap.ext
    intro v
    simp only [Pi.smul_apply, smul_apply, tracefreeMassChartCorrectionRaw_on_target g p χ hs _ hz v]
    have hU : ((c • U).1 : ∀ x, TangentSpace model x →L[ℝ] TangentSpace model x) = c • U.1 := rfl
    rw [hU, endomorphismCoordinate_smul]
    simp only [Pi.smul_apply, smul_smul, comp_smul, smul_comp, smul_sub, smul_add]
    module
  · simp only [Pi.smul_apply, tracefreeMassChartCorrectionRaw_off_target g p χ hs _ hz, smul_zero]

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] in
lemma tracefreeDerivativeChartRaw_add (g : SmoothMetric M) (p : M)
    (χ : C^∞⟮model, M; ℝ⟯) (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (U V : TracefreeSmooth g) : tracefreeDerivativeChartRaw g p χ (U + V) =
      tracefreeDerivativeChartRaw g p χ U + tracefreeDerivativeChartRaw g p χ V := by
  have h := tracefreeChartRaw_fderiv g p χ (U + V)
  rw [tracefreeMassChartRaw_add] at h
  have hf : fderiv ℝ (tracefreeMassChartRaw g p χ U + tracefreeMassChartRaw g p χ V) =
      fderiv ℝ (tracefreeMassChartRaw g p χ U) + fderiv ℝ (tracefreeMassChartRaw g p χ V) := by
    funext z
    exact fderiv_add ((tracefreeMassChartRaw_contDiff g p χ hs U).differentiable (by simp) z)
      ((tracefreeMassChartRaw_contDiff g p χ hs V).differentiable (by simp) z)
  rw [hf, tracefreeChartRaw_fderiv g p χ U, tracefreeChartRaw_fderiv g p χ V,
    tracefreeMassChartCorrectionRaw_add g p χ hs U V] at h
  exact (add_right_cancel ((by abel :
    _ = tracefreeDerivativeChartRaw g p χ U + tracefreeDerivativeChartRaw g p χ V +
      (tracefreeMassChartCorrectionRaw g p χ U + tracefreeMassChartCorrectionRaw g p χ V)).symm.trans h)).symm

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] in
lemma tracefreeDerivativeChartRaw_smul (g : SmoothMetric M) (p : M)
    (χ : C^∞⟮model, M; ℝ⟯) (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source)
    (c : ℝ) (U : TracefreeSmooth g) : tracefreeDerivativeChartRaw g p χ (c • U) =
      c • tracefreeDerivativeChartRaw g p χ U := by
  have h := tracefreeChartRaw_fderiv g p χ (c • U)
  rw [tracefreeMassChartRaw_smul] at h
  have hf : fderiv ℝ (c • tracefreeMassChartRaw g p χ U) =
      c • fderiv ℝ (tracefreeMassChartRaw g p χ U) := by
    funext z
    exact fderiv_const_smul ((tracefreeMassChartRaw_contDiff g p χ hs U).differentiable (by simp) z) c
  rw [hf, tracefreeChartRaw_fderiv g p χ U, tracefreeMassChartCorrectionRaw_smul g p χ hs c U,
    smul_add] at h
  exact (add_right_cancel h).symm

end CriticalPoint
