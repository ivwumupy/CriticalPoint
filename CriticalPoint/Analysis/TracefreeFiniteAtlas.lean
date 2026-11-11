module

import CriticalPoint.Spectral.TracefreeH1
import CriticalPoint.Analysis.TracefreePairingRegularity
import CriticalPoint.Analysis.TracefreeChartRaw
public import CriticalPoint.Analysis.TracefreeH1ChartLocalization
import CriticalPoint.Geometry.MetricChartUniformBounds
import CriticalPoint.Geometry.ChartPartitionOfUnity
import CriticalPoint.Geometry.ChartScalarExtension
import CriticalPoint.Geometry.MetricChartVolumeBochner
import CriticalPoint.Geometry.RiemannianVolumeFinite
import Mathlib.Tactic

/-!
# Finite-atlas lower bounds for the native tracefree tensor completions

For the original smooth metric on a compact Hausdorff smooth Borel surface,
`exists_tracefree_finiteAtlas_lowerBounds` constructs an actual finite smooth
nonnegative chart partition and one positive constant controlling the native
mass and covariant-derivative norm squares by the sum of their genuine localized
coordinate L2 norm squares. The derivative chart values retain the full native
operator norm on `Plane →L[ℝ] (Plane →L[ℝ] Plane)`. No dependent measurable
bundle field, injectivity, compatibility, or norm-comparison premise is assumed.

On smooth sections, expand the original metric Hilbert--Schmidt energies in a
true orthonormal basis. Inverse canonical chart-frame estimates bound these
energies by coordinate operator norms; they do not identify the two norms.
Compact metric quadratic estimates give uniform bounds for the true frame and
its inverse on each cutoff's actual compact chart image. Genuine chart-volume
transport and a compact density upper bound then control each cutoff-weighted
geometric energy by the Euclidean L2 norm of its actual raw chart field.

Finite Cauchy--Schwarz applied to the partition sum gives the global smooth
inequality. The actual completed chart maps agree almost everywhere with those
raw fields on smooth tensors, and are continuous. The smooth range is dense in
each original component completion, so the two inequalities extend independently
to the native mass and derivative completions. Empty manifolds require no special
nonempty hypothesis. Cutoff-zero and off-source cases use vanishing, never
cutoff division; no Christoffel correction enters these lower comparisons.
The single-chart smooth mass bound is public for localization and smooth
reconstruction of the native mass completion.

This is the standard local-to-global tensor Sobolev norm comparison needed for
the native H1 realization behind Gu--Yau, `critical-points.pdf`, Theorem 3.6 and
the local compactness step of Proposition 4.3. Mass-map injectivity and compactness
are separate consequences, not asserted or assumed here.
-/

public section

open Bundle MeasureTheory Set ContinuousLinearMap
open scoped Manifold ContDiff BigOperators Topology
noncomputable section
namespace CriticalPoint

local instance finiteAtlasEndNormed : NormedAddCommGroup (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance finiteAtlasEndSpace : NormedSpace ℝ (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedSpace
local instance finiteAtlasDerivativeEndNormed : NormedAddCommGroup (Plane →L[ℝ] (Plane →L[ℝ] Plane)) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance finiteAtlasDerivativeEndSpace : NormedSpace ℝ (Plane →L[ℝ] (Plane →L[ℝ] Plane)) :=
  ContinuousLinearMap.toNormedSpace

private theorem inverse_coordinate_mass_hs_bound
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : OrthonormalBasis (Fin 2) ℝ E) (e : E ≃L[ℝ] F)
    (A : E →L[ℝ] E) (C : F →L[ℝ] F)
    (hC : ∀ v, e (A v) = C (e v)) :
    (∑ i, ‖A (b i)‖ ^ 2) ≤
      2 * (‖(e.symm : F →L[ℝ] E)‖ * ‖(e : E →L[ℝ] F)‖) ^ 2 * ‖C‖ ^ 2 := by
  have heach (i : Fin 2) : ‖A (b i)‖ ≤
      ‖(e.symm : F →L[ℝ] E)‖ * ‖C‖ * ‖(e : E →L[ℝ] F)‖ := by
    calc
      _ = ‖e.symm (C (e (b i)))‖ := by rw [← hC, e.symm_apply_apply]
      _ ≤ ‖(e.symm : F →L[ℝ] E)‖ * ‖C (e (b i))‖ := (e.symm : F →L[ℝ] E).le_opNorm _
      _ ≤ ‖(e.symm : F →L[ℝ] E)‖ * (‖C‖ * ‖e (b i)‖) :=
        mul_le_mul_of_nonneg_left (C.le_opNorm _) (norm_nonneg _)
      _ ≤ ‖(e.symm : F →L[ℝ] E)‖ * (‖C‖ * (‖(e : E →L[ℝ] F)‖ * ‖b i‖)) := by
        gcongr
        exact (e : E →L[ℝ] F).le_opNorm _
      _ = _ := by rw [b.norm_eq_one, mul_one]; ring
  calc
    _ ≤ ∑ _i : Fin 2,
        (‖(e.symm : F →L[ℝ] E)‖ * ‖C‖ * ‖(e : E →L[ℝ] F)‖) ^ 2 := by
      exact Finset.sum_le_sum fun i _ ↦ (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (heach i)
    _ = _ := by simp only [Fin.sum_univ_two]; ring

private theorem inverse_coordinate_derivative_hs_bound
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : OrthonormalBasis (Fin 2) ℝ E) (e : E ≃L[ℝ] F)
    (A : E →L[ℝ] E →L[ℝ] E) (C : F →L[ℝ] F →L[ℝ] F)
    (hC : ∀ v w, e (A v w) = C (e v) (e w)) :
    (∑ i, ∑ j, ‖A (b i) (b j)‖ ^ 2) ≤
      4 * (‖(e.symm : F →L[ℝ] E)‖ * ‖(e : E →L[ℝ] F)‖ ^ 2) ^ 2 * ‖C‖ ^ 2 := by
  have heach (i j : Fin 2) : ‖A (b i) (b j)‖ ≤
      ‖(e.symm : F →L[ℝ] E)‖ * ‖C‖ * ‖(e : E →L[ℝ] F)‖ ^ 2 := by
    calc
      _ = ‖e.symm (C (e (b i)) (e (b j)))‖ := by rw [← hC, e.symm_apply_apply]
      _ ≤ ‖(e.symm : F →L[ℝ] E)‖ * ‖C (e (b i)) (e (b j))‖ := (e.symm : F →L[ℝ] E).le_opNorm _
      _ ≤ ‖(e.symm : F →L[ℝ] E)‖ * (‖C‖ * ‖e (b i)‖ * ‖e (b j)‖) :=
        mul_le_mul_of_nonneg_left (C.le_opNorm₂ _ _) (norm_nonneg _)
      _ ≤ ‖(e.symm : F →L[ℝ] E)‖ *
          (‖C‖ * (‖(e : E →L[ℝ] F)‖ * ‖b i‖) *
            (‖(e : E →L[ℝ] F)‖ * ‖b j‖)) := by
        gcongr
        exact (e : E →L[ℝ] F).le_opNorm _
        exact (e : E →L[ℝ] F).le_opNorm _
      _ = _ := by rw [b.norm_eq_one, b.norm_eq_one, mul_one]; ring
  calc
    _ ≤ ∑ _i : Fin 2, ∑ _j : Fin 2,
        (‖(e.symm : F →L[ℝ] E)‖ * ‖C‖ * ‖(e : E →L[ℝ] F)‖ ^ 2) ^ 2 := by
      exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (heach i j)
    _ = _ := by simp only [Fin.sum_univ_two]; ring

private theorem inverse_coordinate_mass_cutoff_bound
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : OrthonormalBasis (Fin 2) ℝ E) (e : E ≃L[ℝ] F)
    (A : E →L[ℝ] E) (C : F →L[ℝ] F)
    (hC : ∀ v, e (A v) = C (e v)) (r : ℝ)
    {a d : ℝ} (ha : 0 ≤ a) (_hd : 0 ≤ d)
    (heinv : ‖(e.symm : F →L[ℝ] E)‖ ≤ a) (he : ‖(e : E →L[ℝ] F)‖ ≤ d) :
    r ^ 2 * (∑ i, ‖A (b i)‖ ^ 2) ≤ 2 * (a * d) ^ 2 * ‖r • C‖ ^ 2 := by
  have h := inverse_coordinate_mass_hs_bound b e (r • A) (r • C)
    (fun v ↦ by simp only [smul_apply, map_smul, hC])
  have hsum : (∑ i, ‖(r • A) (b i)‖ ^ 2) = r ^ 2 * ∑ i, ‖A (b i)‖ ^ 2 := by
    simp only [smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Finset.mul_sum]
  rw [hsum] at h
  apply h.trans
  gcongr

private theorem inverse_coordinate_derivative_cutoff_bound
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : OrthonormalBasis (Fin 2) ℝ E) (e : E ≃L[ℝ] F)
    (A : E →L[ℝ] E →L[ℝ] E) (C : F →L[ℝ] F →L[ℝ] F)
    (hC : ∀ v w, e (A v w) = C (e v) (e w)) (r : ℝ)
    {a d : ℝ} (ha : 0 ≤ a) (_hd : 0 ≤ d)
    (heinv : ‖(e.symm : F →L[ℝ] E)‖ ≤ a) (he : ‖(e : E →L[ℝ] F)‖ ≤ d) :
    r ^ 2 * (∑ i, ∑ j, ‖A (b i) (b j)‖ ^ 2) ≤
      4 * (a * d ^ 2) ^ 2 * ‖r • C‖ ^ 2 := by
  have h := inverse_coordinate_derivative_hs_bound b e (r • A) (r • C)
    (fun v w ↦ by simp only [smul_apply, map_smul, hC])
  have hsum : (∑ i, ∑ j, ‖(r • A) (b i) (b j)‖ ^ 2) =
      r ^ 2 * ∑ i, ∑ j, ‖A (b i) (b j)‖ ^ 2 := by
    simp only [smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Finset.mul_sum]
  rw [hsum] at h
  apply h.trans
  gcongr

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

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]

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

private theorem native_mass_coordinate_lower (g : SmoothMetric M) (p x : M)
    (hx : x ∈ (extChartAt model p).source) (U : TracefreeSmooth g) (r : ℝ)
    {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ‖(trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ x‖ ≤ a →
    ‖(trivializationAt Plane (TangentSpace model : M → Type _) p).continuousLinearMapAt ℝ x‖ ≤ d →
    r ^ 2 * tracefreeMassIntegrand g U U x ≤ 2 * (a * d) ^ 2 *
      ‖r • inCoordinates Plane (TangentSpace model : M → Type _) Plane
        (TangentSpace model : M → Type _) p x p x (U.1 x)‖ ^ 2 := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro hsi hsf
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  have hτ : x ∈ τ.baseSet := by
    simpa only [τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hx
  let e := τ.continuousLinearEquivAt ℝ x hτ
  let C := inCoordinates Plane (TangentSpace model : M → Type _) Plane
    (TangentSpace model : M → Type _) p x p x (U.1 x)
  have hC (v : TangentSpace model x) : e (U.1 x v) = C (e v) := by
    dsimp only [C]
    rw [inCoordinates_eq hτ hτ]
    change e (U.1 x v) = e (U.1 x (e.symm (e v)))
    rw [e.symm_apply_apply]
  have h := inverse_coordinate_mass_cutoff_bound (tracefreeBasis g x) e (U.1 x) C hC r ha hd
    (by simpa only [e, Trivialization.symm_continuousLinearEquivAt_eq'] using hsi)
    (by simpa only [e, Trivialization.coe_continuousLinearEquivAt_eq'] using hsf)
  simpa only [tracefreeMassIntegrand, real_inner_self_eq_norm_sq, C] using h

private theorem native_derivative_coordinate_lower (g : SmoothMetric M) (p x : M)
    (hx : x ∈ (extChartAt model p).source) (U : TracefreeSmooth g) (r : ℝ)
    {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∀ N : Plane →L[ℝ] Plane →L[ℝ] Plane,
    (∀ v w, N v w = (trivializationAt Plane (TangentSpace model : M → Type _) p).continuousLinearMapAt ℝ x
      (endomorphismDerivative U.1 x
        ((trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ x v)
        ((trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ x w))) →
    ‖(trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ x‖ ≤ a →
    ‖(trivializationAt Plane (TangentSpace model : M → Type _) p).continuousLinearMapAt ℝ x‖ ≤ d →
    r ^ 2 * tracefreeDerivativeIntegrand g U U x ≤ 4 * (a * d ^ 2) ^ 2 * ‖r • N‖ ^ 2 := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro N hN hsi hsf
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  have hτ : x ∈ τ.baseSet := by
    simpa only [τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hx
  let e := τ.continuousLinearEquivAt ℝ x hτ
  have hC (v w : TangentSpace model x) : e (endomorphismDerivative U.1 x v w) = N (e v) (e w) := by
    rw [hN]
    change e (endomorphismDerivative U.1 x v w) = τ.continuousLinearMapAt ℝ x
      (endomorphismDerivative U.1 x (τ.symmL ℝ x (e v)) (τ.symmL ℝ x (e w)))
    rw [← τ.coe_continuousLinearEquivAt_eq' hτ,
      ← τ.symm_continuousLinearEquivAt_eq' hτ]
    change e (endomorphismDerivative U.1 x v w) = e
      (endomorphismDerivative U.1 x (e.symm (e v)) (e.symm (e w)))
    rw [e.symm_apply_apply, e.symm_apply_apply]
  have h := inverse_coordinate_derivative_cutoff_bound (tracefreeBasis g x) e
    (endomorphismDerivative U.1 x) N hC r ha hd
    (by simpa only [e, Trivialization.symm_continuousLinearEquivAt_eq'] using hsi)
    (by simpa only [e, Trivialization.coe_continuousLinearEquivAt_eq'] using hsf)
  simpa only [tracefreeDerivativeIntegrand, real_inner_self_eq_norm_sq] using h

private theorem native_mass_cutoff_pointwise_lower (g : SmoothMetric M) (p : M)
    (χ : M → ℝ) (hsource : tsupport χ ⊆ (extChartAt model p).source)
    {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    (∀ z ∈ (extChartAt model p) '' tsupport χ,
      ‖(trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ
        ((extChartAt model p).symm z)‖ ≤ a ∧
      ‖(trivializationAt Plane (TangentSpace model : M → Type _) p).continuousLinearMapAt ℝ
        ((extChartAt model p).symm z)‖ ≤ d) →
    ∀ (U : TracefreeSmooth g) (Q : Plane → Plane →L[ℝ] Plane),
      (∀ x ∈ (extChartAt model p).source, Q (extChartAt model p x) = χ x •
        inCoordinates Plane (TangentSpace model : M → Type _) Plane
          (TangentSpace model : M → Type _) p x p x (U.1 x)) →
      ∀ x, χ x ^ 2 * tracefreeMassIntegrand g U U x ≤
        (2 * (a * d) ^ 2) * chartScalarExtension p (fun z ↦ ‖Q z‖ ^ 2) x := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro hframe U Q hQ x
  by_cases hz : χ x = 0
  · rw [hz, zero_pow (by decide : 2 ≠ 0), zero_mul]
    apply mul_nonneg (by positivity)
    exact Set.indicator_nonneg (fun z _ ↦ sq_nonneg _) x
  · have hxχ : x ∈ tsupport χ := subset_tsupport χ hz
    have hx : x ∈ (extChartAt model p).source := hsource hxχ
    have hframex := hframe (extChartAt model p x) ⟨x, hxχ, rfl⟩
    rw [(extChartAt model p).left_inv hx] at hframex
    have h := native_mass_coordinate_lower g p x hx U (χ x) ha hd hframex.1 hframex.2
    simpa only [chartScalarExtension, Set.indicator_of_mem hx, Function.comp_apply, hQ x hx] using h

private theorem native_derivative_cutoff_pointwise_lower (g : SmoothMetric M) (p : M)
    (χ : M → ℝ) (hsource : tsupport χ ⊆ (extChartAt model p).source)
    {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    (∀ z ∈ (extChartAt model p) '' tsupport χ,
      ‖(trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ
        ((extChartAt model p).symm z)‖ ≤ a ∧
      ‖(trivializationAt Plane (TangentSpace model : M → Type _) p).continuousLinearMapAt ℝ
        ((extChartAt model p).symm z)‖ ≤ d) →
    ∀ (U : TracefreeSmooth g) (Q : Plane → Plane →L[ℝ] Plane →L[ℝ] Plane),
      (∀ x ∈ (extChartAt model p).source, ∀ v w, Q (extChartAt model p x) v w = χ x •
        (trivializationAt Plane (TangentSpace model : M → Type _) p).continuousLinearMapAt ℝ x
          (endomorphismDerivative U.1 x
            ((trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ x v)
            ((trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ x w))) →
      ∀ x, χ x ^ 2 * tracefreeDerivativeIntegrand g U U x ≤
        (4 * (a * d ^ 2) ^ 2) * chartScalarExtension p (fun z ↦ ‖Q z‖ ^ 2) x := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro hframe U Q hQ x
  by_cases hz : χ x = 0
  · rw [hz, zero_pow (by decide : 2 ≠ 0), zero_mul]
    apply mul_nonneg (by positivity)
    exact Set.indicator_nonneg (fun z _ ↦ sq_nonneg _) x
  · have hxχ : x ∈ tsupport χ := subset_tsupport χ hz
    have hx : x ∈ (extChartAt model p).source := hsource hxχ
    have hframex := hframe (extChartAt model p x) ⟨x, hxχ, rfl⟩
    rw [(extChartAt model p).left_inv hx] at hframex
    let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
    have hτ : x ∈ τ.baseSet := by
      simpa only [τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hx
    let e := τ.continuousLinearEquivAt ℝ x hτ
    let N : Plane →L[ℝ] Plane →L[ℝ] Plane :=
      (e.arrowCongr (e.arrowCongr e)) (endomorphismDerivative U.1 x)
    have hN (v w : Plane) : N v w = τ.continuousLinearMapAt ℝ x
        (endomorphismDerivative U.1 x (τ.symmL ℝ x v) (τ.symmL ℝ x w)) := by
      simp only [N, ContinuousLinearEquiv.arrowCongr_apply, e,
        Trivialization.symm_continuousLinearEquivAt_eq,
        Trivialization.coe_continuousLinearEquivAt_eq]
    have hQN : Q (extChartAt model p x) = χ x • N := by
      apply ContinuousLinearMap.ext
      intro v
      apply ContinuousLinearMap.ext
      intro w
      simp only [smul_apply, hN]
      exact hQ x hx v w
    have h := native_derivative_coordinate_lower g p x hx U (χ x) ha hd N hN hframex.1 hframex.2
    simpa only [chartScalarExtension, Set.indicator_of_mem hx, Function.comp_apply, hQN] using h

omit [IsManifold model ∞ M] in
private theorem continuous_chartScalarExtension [T2Space M] (p : M) (φ : Plane → ℝ)
    (hφ : Continuous φ) (hcompact : HasCompactSupport φ)
    (htarget : tsupport φ ⊆ (extChartAt model p).target) :
    Continuous (chartScalarExtension p φ) ∧
      tsupport (chartScalarExtension p φ) ⊆ (extChartAt model p).source := by
  let e := extChartAt model p
  let K : Set M := e.symm '' tsupport φ
  have hK : IsCompact K :=
    hcompact.image_of_continuousOn ((continuousOn_extChartAt_symm p).mono htarget)
  have hKsource : K ⊆ e.source := by
    rintro x ⟨z, hz, rfl⟩
    exact e.map_target (htarget hz)
  have hzero (x : M) (hx : x ∉ K) : chartScalarExtension p φ x = 0 := by
    by_cases hs : x ∈ e.source
    · have hz : φ (e x) = 0 := by
        by_contra hn
        exact hx ⟨e x, subset_tsupport φ hn, e.left_inv hs⟩
      change e.source.indicator (φ ∘ e) x = 0
      rw [indicator_of_mem hs]
      exact hz
    · exact indicator_of_notMem hs _
  have hsupport : tsupport (chartScalarExtension p φ) ⊆ K :=
    closure_minimal (Function.support_subset_iff'.mpr hzero) hK.isClosed
  refine ⟨continuous_iff_continuousAt.mpr (fun x ↦ ?_), hsupport.trans hKsource⟩
  by_cases hx : x ∈ e.source
  · have heq : chartScalarExtension p φ =ᶠ[𝓝 x] φ ∘ e := by
      filter_upwards [(isOpen_extChartAt_source (I := model) p).mem_nhds hx] with y hy
      exact indicator_of_mem hy _
    exact (hφ.continuousAt.comp (continuousOn_extChartAt p |>.continuousAt
      ((isOpen_extChartAt_source (I := model) p).mem_nhds hx))).congr_of_eventuallyEq heq
  · have hxK : x ∉ K := fun h ↦ hx (hKsource h)
    have heq : chartScalarExtension p φ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxK] with y hy
      exact hzero y hy
    exact continuousAt_const.congr_of_eventuallyEq heq

variable [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

private theorem integral_chartScalarExtension_le (g : SmoothMetric M) (p : M)
    (φ : Plane → ℝ) (hφ : Continuous φ) (hcompact : HasCompactSupport φ)
    (htarget : tsupport φ ⊆ (extChartAt model p).target) (hφ0 : ∀ z, 0 ≤ φ z)
    {D : ℝ} (hD : ∀ z ∈ tsupport φ, metricDensity g p z ≤ D) :
    (∫ x, chartScalarExtension p φ x ∂riemannianVolume g) ≤ D * ∫ z, φ z := by
  let f := chartScalarExtension p φ
  obtain ⟨hf, hfs⟩ := continuous_chartScalarExtension p φ hφ hcompact htarget
  have hfi : Integrable f (riemannianVolume g) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hv : (riemannianVolume g).restrict (extChartAt model p).source =
      metricChartVolume g p :=
    (Classical.choose_spec (existsUnique_riemannianVolume g).exists) p
  have hfmi : Integrable f (metricChartVolume g p) := hv ▸ hfi.restrict
  have he : (∫ x, f x ∂riemannianVolume g) = ∫ x, f x ∂metricChartVolume g p := by
    rw [← hv]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    exact image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (hfs hm))
  rw [he, (integral_metricChartVolume g p f hf.measurable hfmi).2]
  have hphi : Integrable φ volume := hφ.integrable_of_hasCompactSupport hcompact
  have hpull (z : Plane) (hz : z ∈ (extChartAt model p).target) :
      f ((extChartAt model p).symm z) = φ z := by
    change (extChartAt model p).source.indicator (φ ∘ extChartAt model p)
      ((extChartAt model p).symm z) = φ z
    rw [Set.indicator_of_mem ((extChartAt model p).map_target hz)]
    exact congrArg φ ((extChartAt model p).right_inv hz)
  have hle : (∫ z in (extChartAt model p).target,
      metricDensity g p z * f ((extChartAt model p).symm z)) ≤
      ∫ z in (extChartAt model p).target, D * φ z := by
    refine integral_mono_of_nonneg ?_ ((hphi.const_mul D).restrict) ?_
    · filter_upwards [ae_restrict_mem (isOpen_extChartAt_target (I := model) p).measurableSet]
        with z hz
      rw [hpull z hz]
      exact mul_nonneg ((metricDensity_pos_and_contDiffOn g p).1 z hz).le (hφ0 z)
    · filter_upwards [ae_restrict_mem (isOpen_extChartAt_target (I := model) p).measurableSet]
        with z hz
      rw [hpull z hz]
      by_cases hs : z ∈ tsupport φ
      · exact mul_le_mul_of_nonneg_right (hD z hs) (hφ0 z)
      · rw [image_eq_zero_of_notMem_tsupport hs, mul_zero, mul_zero]
  refine hle.trans_eq ?_
  rw [integral_const_mul]
  congr 1
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  exact image_eq_zero_of_notMem_tsupport (fun hm ↦ hz (htarget hm))

private theorem norm_sq_toLp_two {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] {μ : Measure α} (f : α → F) (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [Lp.norm_toLp]
  have he := hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at he
  rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at he
  rw [he, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  exact Real.sq_sqrt (integral_nonneg (fun x ↦ sq_nonneg ‖f x‖))

private theorem integral_chart_norm_sq_le {F : Type*} [NormedAddCommGroup F]
    (g : SmoothMetric M) (p : M) (Q : Plane → F)
    (hQ : Continuous Q) (hcompact : HasCompactSupport Q)
    (htarget : tsupport Q ⊆ (extChartAt model p).target) {D : ℝ}
    (hD : ∀ z ∈ tsupport Q, metricDensity g p z ≤ D) (hQ2 : MemLp Q 2 volume) :
    (∫ x, chartScalarExtension p (fun z ↦ ‖Q z‖ ^ 2) x ∂riemannianVolume g) ≤
      D * ‖hQ2.toLp Q‖ ^ 2 := by
  have hs : tsupport (fun z ↦ ‖Q z‖ ^ 2) ⊆ tsupport Q :=
    tsupport_comp_subset (g := fun v : F ↦ ‖v‖ ^ 2) (by simp) Q
  have hc : HasCompactSupport (fun z ↦ ‖Q z‖ ^ 2) :=
    hcompact.comp_left (g := fun v : F ↦ ‖v‖ ^ 2) (by simp)
  rw [norm_sq_toLp_two]
  exact integral_chartScalarExtension_le g p _ (hQ.norm.pow 2) hc (hs.trans htarget)
    (fun z ↦ sq_nonneg _) (fun z hz ↦ hD z (hs hz))

private theorem local_energy_of_coordinate_lower {F : Type*} [NormedAddCommGroup F]
    (g : SmoothMetric M) (p : M) (χ : M → ℝ) (hχ : Continuous χ)
    (part : TracefreePairingPart) (U : TracefreeSmooth g)
    (Q : Plane → F) (hQ : Continuous Q) (hcompact : HasCompactSupport Q)
    (htarget : tsupport Q ⊆ (extChartAt model p).target)
    {A D : ℝ} (hA : 0 ≤ A) (hD : ∀ z ∈ tsupport Q, metricDensity g p z ≤ D)
    (hQ2 : MemLp Q 2 volume)
    (hpoint : ∀ x, χ x ^ 2 * tracefreeIntegrand g part U U x ≤
      A * chartScalarExtension p (fun z ↦ ‖Q z‖ ^ 2) x) :
    (∫ x, χ x ^ 2 * tracefreeIntegrand g part U U x ∂riemannianVolume g) ≤
      (A * D) * ‖hQ2.toLp Q‖ ^ 2 := by
  have hi : Integrable (fun x ↦ χ x ^ 2 * tracefreeIntegrand g part U U x) (riemannianVolume g) :=
    ((hχ.pow 2).mul (tracefreeIntegrand_continuous g part U U)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hs : tsupport (fun z ↦ ‖Q z‖ ^ 2) ⊆ tsupport Q :=
    tsupport_comp_subset (g := fun v : F ↦ ‖v‖ ^ 2) (by simp) Q
  have hc : HasCompactSupport (fun z ↦ ‖Q z‖ ^ 2) :=
    hcompact.comp_left (g := fun v : F ↦ ‖v‖ ^ 2) (by simp)
  have hExt := (continuous_chartScalarExtension p _ (hQ.norm.pow 2) hc (hs.trans htarget)).1
  have hExtI := hExt.integrable_of_hasCompactSupport (μ := riemannianVolume g)
    (HasCompactSupport.of_compactSpace _)
  calc
    _ ≤ ∫ x, A * chartScalarExtension p (fun z ↦ ‖Q z‖ ^ 2) x ∂riemannianVolume g :=
      integral_mono hi (hExtI.const_mul A) hpoint
    _ = A * ∫ x, chartScalarExtension p (fun z ↦ ‖Q z‖ ^ 2) x ∂riemannianVolume g :=
      integral_const_mul _ _
    _ ≤ A * (D * ‖hQ2.toLp Q‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (integral_chart_norm_sq_le g p Q hQ hcompact htarget hD hQ2) hA
    _ = _ := by ring

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] in
private theorem exists_cutoff_frame_density_constants (g : SmoothMetric M) (p : M)
    (χ : M → ℝ) (hsource : tsupport χ ⊆ (extChartAt model p).source) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ a d D : ℝ, 0 ≤ a ∧ 0 ≤ d ∧ 0 < D ∧
      IsCompact ((extChartAt model p) '' tsupport χ) ∧
      ((extChartAt model p) '' tsupport χ ⊆ (extChartAt model p).target) ∧
      ∀ z ∈ (extChartAt model p) '' tsupport χ,
        metricDensity g p z ≤ D ∧
        ‖(trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ
          ((extChartAt model p).symm z)‖ ≤ a ∧
        ‖(trivializationAt Plane (TangentSpace model : M → Type _) p).continuousLinearMapAt ℝ
          ((extChartAt model p).symm z)‖ ≤ d := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let K : Set Plane := (extChartAt model p) '' tsupport χ
  have hK : IsCompact K := (HasCompactSupport.of_compactSpace χ).image_of_continuousOn
    ((continuousOn_extChartAt p).mono hsource)
  have hKt : K ⊆ (extChartAt model p).target := by
    rintro z ⟨x, hx, rfl⟩
    exact (extChartAt model p).map_source (hsource hx)
  obtain ⟨a, d, ha, hd, hframe⟩ := exists_chart_frame_opNorm_bounds g p K hK hKt
  obtain ⟨c, D, hc, hcD, hmetric⟩ := exists_metricChart_uniformBounds g p K hK hKt
  exact ⟨a, d, D, ha, hd, hc.trans_le hcD, hK, hKt,
    fun z hz ↦ ⟨(hmetric z hz).2.1, hframe z hz⟩⟩

private theorem exists_native_mass_cutoff_lower (g : SmoothMetric M) (p : M)
    (χ : M → ℝ) (hχ : Continuous χ)
    (hsource : tsupport χ ⊆ (extChartAt model p).source) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : TracefreeSmooth g) (Q : Plane → Plane →L[ℝ] Plane),
      Continuous Q → tsupport Q ⊆ (extChartAt model p) '' tsupport χ →
      (∀ x ∈ (extChartAt model p).source, Q (extChartAt model p x) = χ x •
        inCoordinates Plane (TangentSpace model : M → Type _) Plane
          (TangentSpace model : M → Type _) p x p x (U.1 x)) →
      ∀ hQ2 : MemLp Q 2 volume,
        (∫ x, χ x ^ 2 * tracefreeMassIntegrand g U U x ∂riemannianVolume g) ≤
          C * ‖hQ2.toLp Q‖ ^ 2 := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨a, d, D, ha, hd, hD, hK, hKt, hbound⟩ := exists_cutoff_frame_density_constants g p χ hsource
  let A := 2 * (a * d) ^ 2
  refine ⟨1 + A * D, by dsimp [A]; positivity, ?_⟩
  intro U Q hQ hQs hQon hQ2
  have hQc : HasCompactSupport Q := hK.of_isClosed_subset (isClosed_tsupport Q) hQs
  have hpoint := native_mass_cutoff_pointwise_lower g p χ hsource ha hd
    (fun z hz ↦ (hbound z hz).2) U Q hQon
  have h := local_energy_of_coordinate_lower g p χ hχ .mass U Q hQ hQc (hQs.trans hKt)
    (by dsimp [A]; positivity : 0 ≤ A) (fun z hz ↦ (hbound z (hQs hz)).1) hQ2 hpoint
  exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (sq_nonneg _))

private theorem exists_native_derivative_cutoff_lower (g : SmoothMetric M) (p : M)
    (χ : M → ℝ) (hχ : Continuous χ)
    (hsource : tsupport χ ⊆ (extChartAt model p).source) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ C : ℝ, 0 < C ∧ ∀ (U : TracefreeSmooth g) (Q : Plane → Plane →L[ℝ] Plane →L[ℝ] Plane),
      Continuous Q → tsupport Q ⊆ (extChartAt model p) '' tsupport χ →
      (∀ x ∈ (extChartAt model p).source, ∀ v w, Q (extChartAt model p x) v w = χ x •
        (trivializationAt Plane (TangentSpace model : M → Type _) p).continuousLinearMapAt ℝ x
          (endomorphismDerivative U.1 x
            ((trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ x v)
            ((trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ x w))) →
      ∀ hQ2 : MemLp Q 2 volume,
        (∫ x, χ x ^ 2 * tracefreeDerivativeIntegrand g U U x ∂riemannianVolume g) ≤
          C * ‖hQ2.toLp Q‖ ^ 2 := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨a, d, D, ha, hd, hD, hK, hKt, hbound⟩ := exists_cutoff_frame_density_constants g p χ hsource
  let A := 4 * (a * d ^ 2) ^ 2
  refine ⟨1 + A * D, by dsimp [A]; positivity, ?_⟩
  intro U Q hQ hQs hQon hQ2
  have hQc : HasCompactSupport Q := hK.of_isClosed_subset (isClosed_tsupport Q) hQs
  have hpoint := native_derivative_cutoff_pointwise_lower g p χ hsource ha hd
    (fun z hz ↦ (hbound z hz).2) U Q hQon
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hDq (z : Plane) (hz : z ∈ tsupport Q) : metricDensity g p z ≤ D :=
    (hbound z (hQs hz)).1
  have htarget : tsupport Q ⊆ (extChartAt model p).target := hQs.trans hKt
  have h := @local_energy_of_coordinate_lower M _ _ _ _ _ _ _
    (Plane →L[ℝ] Plane →L[ℝ] Plane) inferInstance
    g p χ hχ .derivative U Q hQ hQc htarget A D hA hDq hQ2
  have hh := h hpoint
  exact hh.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (sq_nonneg _))

private theorem exists_tracefreeMassChartRaw_lower (g : SmoothMetric M) (p : M)
    (χ : C^∞⟮model, M; ℝ⟯) (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source) :
    ∃ C : ℝ, 0 < C ∧ ∀ U : TracefreeSmooth g,
      (∫ x, χ x ^ 2 * tracefreeMassIntegrand g U U x ∂riemannianVolume g) ≤
        C * ‖(tracefreeMassChartRaw_memLp g p χ hs U).toLp (tracefreeMassChartRaw g p χ U)‖ ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := exists_native_mass_cutoff_lower g p χ χ.contMDiff.continuous hs
  refine ⟨C, hC, fun U ↦ ?_⟩
  exact hbound U (tracefreeMassChartRaw g p χ U)
    (tracefreeMassChartRaw_contDiff g p χ hs U).continuous
    (tracefreeMassChartRaw_tsupport_subset g p χ hs U)
    (fun x hx ↦ tracefreeMassChartRaw_on_source g p χ U hx)
    (tracefreeMassChartRaw_memLp g p χ hs U)

private theorem exists_tracefreeDerivativeChartRaw_lower (g : SmoothMetric M) (p : M)
    (χ : C^∞⟮model, M; ℝ⟯) (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source) :
    ∃ C : ℝ, 0 < C ∧ ∀ U : TracefreeSmooth g,
      (∫ x, χ x ^ 2 * tracefreeDerivativeIntegrand g U U x ∂riemannianVolume g) ≤
        C * ‖(tracefreeDerivativeChartRaw_memLp g p χ hs U).toLp
          (tracefreeDerivativeChartRaw g p χ U)‖ ^ 2 := by
  let _metricG : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨C, hC, hbound⟩ := exists_native_derivative_cutoff_lower g p χ χ.contMDiff.continuous hs
  refine ⟨C, hC, fun U ↦ ?_⟩
  exact hbound U (tracefreeDerivativeChartRaw g p χ U)
    (tracefreeDerivativeChartRaw_contDiff g p χ hs U).continuous
    (tracefreeDerivativeChartRaw_tsupport_subset g p χ hs U)
    (fun x hx v w ↦ tracefreeDerivativeChartRaw_on_source g p χ U hx v w)
    (tracefreeDerivativeChartRaw_memLp g p χ hs U)

private theorem finite_partition_sq_lower {ι : Type*} [Fintype ι]
    (χ : ι → ℝ) (hχ : ∑ i, χ i = 1) :
    1 ≤ (Fintype.card ι : ℝ) * ∑ i, (χ i) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ χ (fun _ ↦ (1 : ℝ))
  simpa only [mul_one, hχ, one_pow, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, mul_comm] using h

private theorem finite_partition_energy_lower {ι : Type*} [Fintype ι]
    (χ : ι → ℝ) (hχ : ∑ i, χ i = 1) {a : ℝ} (ha : 0 ≤ a) :
    a ≤ (Fintype.card ι : ℝ) * ∑ i, (χ i) ^ 2 * a := by
  have h := mul_le_mul_of_nonneg_right (finite_partition_sq_lower χ hχ) ha
  simpa only [one_mul, Finset.sum_mul, mul_assoc] using h

private theorem finite_partition_integral_lower {α ι : Type*} [MeasurableSpace α]
    [Fintype ι] (μ : Measure α) (χ : ι → α → ℝ) (hχ : ∀ x, ∑ i, χ i x = 1)
    (F : α → ℝ) (hF : Integrable F μ) (hF0 : ∀ x, 0 ≤ F x)
    (hχF : ∀ i, Integrable (fun x ↦ χ i x ^ 2 * F x) μ) :
    (∫ x, F x ∂μ) ≤ (Fintype.card ι : ℝ) * ∑ i, ∫ x, χ i x ^ 2 * F x ∂μ := by
  calc
    _ ≤ ∫ x, (Fintype.card ι : ℝ) * ∑ i, χ i x ^ 2 * F x ∂μ := by
      exact integral_mono hF ((integrable_finsetSum _ (fun i _ ↦ hχF i)).const_mul _)
        (fun x ↦ finite_partition_energy_lower (fun i ↦ χ i x) (hχ x) (hF0 x))
    _ = _ := by rw [integral_const_mul, integral_finsetSum _ (fun i _ ↦ hχF i)]

private theorem lp_eq_toLp_of_ae {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] {μ : Measure α} (q : Lp F 2 μ) (f : α → F)
    (hf : MemLp f 2 μ) (hq : (fun x ↦ q x) =ᵐ[μ] f) : q = hf.toLp f := by
  apply Lp.ext
  exact hq.trans hf.coeFn_toLp.symm

private theorem denseRange_norm_sq_le_sum {S E F ι : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : S → E) (he : DenseRange e) (L : ι → E →L[ℝ] F) (C : ℝ)
    (h : ∀ s, ‖e s‖ ^ 2 ≤ C * ∑ i, ‖L i (e s)‖ ^ 2) :
    ∀ x, ‖x‖ ^ 2 ≤ C * ∑ i, ‖L i x‖ ^ 2 := by
  intro x
  have hc : IsClosed {x : E | ‖x‖ ^ 2 ≤ C * ∑ i, ‖L i x‖ ^ 2} :=
    isClosed_le (continuous_norm.pow 2)
      (continuous_const.mul (continuous_finsetSum _ (fun i _ ↦ (L i).continuous.norm.pow 2)))
  exact he.induction_on x hc h

private theorem finite_partition_local_integrals_lower {α ι : Type*} [MeasurableSpace α]
    [Fintype ι] (μ : Measure α) (χ : ι → α → ℝ) (hχ : ∀ x, ∑ i, χ i x = 1)
    (F : α → ℝ) (hF : Integrable F μ) (hF0 : ∀ x, 0 ≤ F x)
    (hχF : ∀ i, Integrable (fun x ↦ χ i x ^ 2 * F x) μ)
    (q : ι → ℝ) (C : ℝ)
    (hlocal : ∀ i, (∫ x, χ i x ^ 2 * F x ∂μ) ≤ C * q i) :
    (∫ x, F x ∂μ) ≤ ((Fintype.card ι : ℝ) * C) * ∑ i, q i := by
  calc
    _ ≤ (Fintype.card ι : ℝ) * ∑ i, ∫ x, χ i x ^ 2 * F x ∂μ :=
      finite_partition_integral_lower μ χ hχ F hF hF0 hχF
    _ ≤ (Fintype.card ι : ℝ) * ∑ i, C * q i := by
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ ↦ hlocal i)) (by positivity)
    _ = _ := by rw [← Finset.mul_sum, mul_assoc]

private theorem finite_pair_uniform_bound {ι : Type*} [Fintype ι]
    (A B : ι → ℝ) (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i) :
    ∃ C : ℝ, 0 < C ∧ (∀ i, A i ≤ C) ∧ (∀ i, B i ≤ C) := by
  let C := 1 + ∑ i, A i + ∑ i, B i
  have hsa : 0 ≤ ∑ i, A i := Finset.sum_nonneg (fun i _ ↦ hA i)
  have hsb : 0 ≤ ∑ i, B i := Finset.sum_nonneg (fun i _ ↦ hB i)
  refine ⟨C, by dsimp [C]; positivity, ?_, ?_⟩
  · intro i
    have hi : A i ≤ ∑ j, A j := Finset.single_le_sum (fun j _ ↦ hA j) (Finset.mem_univ i)
    dsimp [C]
    linarith
  · intro i
    have hi : B i ≤ ∑ j, B j := Finset.single_le_sum (fun j _ ↦ hB j) (Finset.mem_univ i)
    dsimp [C]
    linarith

omit [MeasurableSpace M] [BorelSpace M] in
private theorem exists_bundled_finite_chart_partition :
    ∃ (n : ℕ) (p : Fin n → M) (χ : Fin n → C^∞⟮model, M; ℝ⟯),
      (∀ i x, 0 ≤ χ i x) ∧ (∀ i, HasCompactSupport (χ i : M → ℝ)) ∧
      (∀ i, tsupport (χ i : M → ℝ) ⊆ (extChartAt model (p i)).source) ∧
      ∀ x, ∑ i, χ i x = 1 := by
  obtain ⟨n, p, χ, hχ, hnonneg, hc, hs, hsum⟩ := exists_finite_chart_partition (M := M)
  exact ⟨n, p, fun i ↦ ⟨χ i, hχ i⟩, hnonneg, hc, hs, hsum⟩

private theorem native_completion_norm_lower {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : SmoothMetric M) (part : TracefreePairingPart) (n : ℕ)
    (χ : Fin n → M → ℝ) (hχ : ∀ i, Continuous (χ i)) (hsum : ∀ x, ∑ i, χ i x = 1)
    (L : Fin n → TracefreeCompletion g part →L[ℝ] F) {A : ℝ}
    (hlocal : ∀ (U : TracefreeSmooth g) (i : Fin n),
      (∫ x, χ i x ^ 2 * tracefreeIntegrand g part U U x ∂riemannianVolume g) ≤
        A * ‖L i (tracefreeSmoothToCompletion g part U)‖ ^ 2) :
    ∀ u, ‖u‖ ^ 2 ≤ (1 + (n : ℝ) * A) * ∑ i, ‖L i u‖ ^ 2 := by
  apply denseRange_norm_sq_le_sum (tracefreeSmoothToCompletion g part)
    (tracefreeSmoothToCompletion_denseRange g part) L (1 + (n : ℝ) * A)
  intro U
  have hnorm : ‖tracefreeSmoothToCompletion g part U‖ ^ 2 =
      ∫ x, tracefreeIntegrand g part U U x ∂riemannianVolume g := by
    rw [← real_inner_self_eq_norm_sq, tracefreeSmoothToCompletion_inner]
    rfl
  rw [hnorm]
  have h := finite_partition_local_integrals_lower (riemannianVolume g) χ hsum
    (tracefreeIntegrand g part U U) (tracefreeIntegrand_integrable g part U U)
    (tracefreeIntegrand_nonneg g part U)
    (fun i ↦ (((hχ i).pow 2).mul (tracefreeIntegrand_continuous g part U U)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (fun i ↦ ‖L i (tracefreeSmoothToCompletion g part U)‖ ^ 2) A (hlocal U)
  simp only [Fintype.card_fin] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
    (Finset.sum_nonneg (fun i _ ↦ sq_nonneg _)))


/-- A single actual chart controls the cutoff-weighted geometric mass by the
native coordinate L2 norm, uniformly over smooth tracefree tensors. -/
theorem exists_tracefreeMassChart_smooth_lower (g : SmoothMetric M) (p : M)
    (χ : C^∞⟮model, M; ℝ⟯) (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source) :
    ∃ C : ℝ, 0 < C ∧ ∀ U : TracefreeSmooth g,
      (∫ x, χ x ^ 2 * tracefreeMassIntegrand g U U x ∂riemannianVolume g) ≤
        C * ‖tracefreeMassChart g p χ hs (tracefreeSmoothToCompletion g .mass U)‖ ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := exists_tracefreeMassChartRaw_lower g p χ hs
  refine ⟨C, hC, fun U ↦ ?_⟩
  have he := lp_eq_toLp_of_ae
    (tracefreeMassChart g p χ hs (tracefreeSmoothToCompletion g .mass U))
    (tracefreeMassChartRaw g p χ U) (tracefreeMassChartRaw_memLp g p χ hs U)
    (tracefreeMassChart_smooth g p χ hs U)
  rw [he]
  exact hbound U

private theorem exists_tracefreeDerivativeChart_smooth_lower (g : SmoothMetric M) (p : M)
    (χ : C^∞⟮model, M; ℝ⟯) (hs : tsupport (χ : M → ℝ) ⊆ (extChartAt model p).source) :
    ∃ C : ℝ, 0 < C ∧ ∀ U : TracefreeSmooth g,
      (∫ x, χ x ^ 2 * tracefreeDerivativeIntegrand g U U x ∂riemannianVolume g) ≤
        C * ‖tracefreeDerivativeChart g p χ hs (tracefreeSmoothToCompletion g .derivative U)‖ ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := exists_tracefreeDerivativeChartRaw_lower g p χ hs
  refine ⟨C, hC, fun U ↦ ?_⟩
  have he := lp_eq_toLp_of_ae
    (tracefreeDerivativeChart g p χ hs (tracefreeSmoothToCompletion g .derivative U))
    (tracefreeDerivativeChartRaw g p χ U) (tracefreeDerivativeChartRaw_memLp g p χ hs U)
    (tracefreeDerivativeChart_smooth g p χ hs U)
  rw [he]
  exact hbound U

/-- A genuine finite smooth chart partition controls the original completed mass
and covariant-derivative norms from below by the actual localized operator L2 norms. -/
theorem exists_tracefree_finiteAtlas_lowerBounds (g : SmoothMetric M) :
    ∃ (n : ℕ) (p : Fin n → M) (χ : Fin n → C^∞⟮model, M; ℝ⟯)
      (hs : ∀ i, tsupport (χ i : M → ℝ) ⊆ (extChartAt model (p i)).source) (C : ℝ),
      (∀ i x, 0 ≤ χ i x) ∧ (∀ i, HasCompactSupport (χ i : M → ℝ)) ∧
      (∀ x, ∑ i, χ i x = 1) ∧ 0 < C ∧
      (∀ a : TracefreeCompletion g .mass,
        ‖a‖ ^ 2 ≤ C * ∑ i, ‖tracefreeMassChart g (p i) (χ i) (hs i) a‖ ^ 2) ∧
      ∀ d : TracefreeCompletion g .derivative,
        ‖d‖ ^ 2 ≤ C * ∑ i, ‖tracefreeDerivativeChart g (p i) (χ i) (hs i) d‖ ^ 2 := by
  obtain ⟨n, p, χ, hnonneg, hcompact, hs, hsum⟩ := exists_bundled_finite_chart_partition (M := M)
  choose A hA hmass using fun i ↦ exists_tracefreeMassChart_smooth_lower g (p i) (χ i) (hs i)
  choose B hB hderiv using fun i ↦ exists_tracefreeDerivativeChart_smooth_lower g (p i) (χ i) (hs i)
  obtain ⟨D, hD, hAD, hBD⟩ := finite_pair_uniform_bound A B (fun i ↦ (hA i).le) (fun i ↦ (hB i).le)
  refine ⟨n, p, χ, hs, 1 + (n : ℝ) * D, hnonneg, hcompact, hsum, by positivity, ?_, ?_⟩
  · apply native_completion_norm_lower (F := Lp (Plane →L[ℝ] Plane) 2 (volume : Measure Plane))
      g .mass n (fun i ↦ (χ i : M → ℝ)) (fun i ↦ (χ i).contMDiff.continuous) hsum
      (fun i ↦ tracefreeMassChart g (p i) (χ i) (hs i))
    intro U i
    exact (hmass i U).trans (mul_le_mul_of_nonneg_right (hAD i) (sq_nonneg _))
  · apply native_completion_norm_lower
      (F := Lp (Plane →L[ℝ] (Plane →L[ℝ] Plane)) 2 (volume : Measure Plane))
      g .derivative n (fun i ↦ (χ i : M → ℝ)) (fun i ↦ (χ i).contMDiff.continuous) hsum
      (fun i ↦ tracefreeDerivativeChart g (p i) (χ i) (hs i))
    intro U i
    exact (hderiv i U).trans (mul_le_mul_of_nonneg_right (hBD i) (sq_nonneg _))

end CriticalPoint
