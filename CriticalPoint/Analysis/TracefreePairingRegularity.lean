module

public import CriticalPoint.Spectral.TracefreeH1
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import CriticalPoint.Geometry.EndomorphismTraceSmoothness
import CriticalPoint.Geometry.RiemannianVolumeFinite
import CriticalPoint.Geometry.GaussianCurvatureSmoothness
import CriticalPoint.Geometry.Gradient
import CriticalPoint.Geometry.LaplacianSmoothness
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regularity of the actual smooth tracefree tensor energy pairings

For the original smooth metric and genuine smooth symmetric tracefree tangent
endomorphisms, every selected mass, induced-derivative, canonical-divergence or
H1 cross integrand is continuous on the Hausdorff surface. On a compact Borel
surface these real functions are genuinely integrable for the original
Riemannian volume. Every diagonal is nonnegative. Its square root belongs to
L2, and its exact eLpNorm is the native seminorm of the same smooth section in
the existing pairing-part wrapper. No regularity of a chosen orthonormal frame
is assumed, and no alternative metric, volume, derivative or completion is used.

Metric symmetry identifies the mass contraction with the actual trace of the
composition. Native Hom trivializations make composition smooth without a
frame choice. Actual divergence smoothness gives the divergence pairing. The
proved pointwise tracefree identity expresses the derivative diagonal through
smooth scalar Laplacian, curvature and actual covariant-derivative trace terms.
Polarization and the genuine induced derivative's additivity give continuous
cross pairings. Compact support and genuine finite chart volume then give L1.
The nonnegative diagonal's continuous square root is in L2; the native integral
formula for its eLpNorm and the public actual pairing norm-square identity give
the exact guard used for chart-localized tensor estimates.

Source role: regularity and scalar energy guards for the actual tracefree H1
localization and compactness argument behind Gu–Yau, `critical-points.pdf`,
Theorem 3.6. The existing native smooth domain and completed pairings are
imported unchanged from `Spectral.TracefreeH1`.
-/

@[expose] public section

open Bundle MeasureTheory ContinuousLinearMap Filter
open scoped Manifold ContDiff BigOperators Topology ENNReal
noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

section ActualMetric
variable [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)]
local instance tracefreePairingRegularityMetricC1 : IsContMDiffRiemannianBundle model 1 Plane
    (fun x : M ↦ TangentSpace model x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

omit [RiemannianBundle (TangentSpace model : M → Type _)]
  [IsContMDiffRiemannianBundle model ∞ Plane (TangentSpace model : M → Type _)] in
private lemma pairing_hom_comp_smooth
    (U V : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y) {x : M}
    (hU : ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane) y (U y)) x)
    (hV : ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane) y (V y)) x) :
    ContMDiffAt model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane) y ((U y).comp (V y))) x := by
  refine (contMDiffAt_hom_bundle _).mpr ⟨contMDiffAt_id, ?_⟩
  have hu := ((contMDiffAt_hom_bundle _).mp hU).2
  have hv := ((contMDiffAt_hom_bundle _).mp hV).2
  apply (hu.clm_comp hv).congr_of_eventuallyEq
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) x
  filter_upwards [τ.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt _ _ x)]
    with y hy
  apply ContinuousLinearMap.ext
  intro w
  change τ.continuousLinearMapAt ℝ y (U y (V y (τ.symmL ℝ y w))) =
    τ.continuousLinearMapAt ℝ y
      (U y (τ.symmL ℝ y (τ.continuousLinearMapAt ℝ y (V y (τ.symmL ℝ y w)))))
  rw [τ.symmL_continuousLinearMapAt hy]

private lemma pairing_derivative_add
    (U V : ∀ y : M, TangentSpace model y →L[ℝ] TangentSpace model y)
    (hU : ContMDiff model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane) y (U y)))
    (hV : ContMDiff model (model.prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun y ↦ TotalSpace.mk' (Plane →L[ℝ] Plane) y (V y))) (x : M) :
    endomorphismDerivative (U + V) x = endomorphismDerivative U x + endomorphismDerivative V x := by
  ext v w
  let Z : ∀ y : M, TangentSpace model y := FiberBundle.extend Plane w
  have hZ := FiberBundle.contMDiffAt_extend (k := ∞) model Plane w
  have hUZ := (hU x).clm_bundle_apply hZ
  have hVZ := (hV x).clm_bundle_apply hZ
  have hsum : (fun y ↦ (U + V) y (Z y)) =
      (fun y ↦ U y (Z y)) + (fun y ↦ V y (Z y)) := rfl
  have hsumD := endomorphismDerivative_apply (U + V)
    (((hU x).add_section (hV x)).mdifferentiableAt (by simp)) Z
    (hZ.mdifferentiableAt (by simp)) v
  have huD := endomorphismDerivative_apply U ((hU x).mdifferentiableAt (by simp)) Z
    (hZ.mdifferentiableAt (by simp)) v
  have hvD := endomorphismDerivative_apply V ((hV x).mdifferentiableAt (by simp)) Z
    (hZ.mdifferentiableAt (by simp)) v
  simp only [Z, FiberBundle.extend_apply_self] at hsumD huD hvD
  rw [hsum, (CovariantDerivative.leviCivitaConnection model M).isCovariantDerivativeOnUniv.add
    (hUZ.mdifferentiableAt (by simp)) (hVZ.mdifferentiableAt (by simp))] at hsumD
  simpa only [Pi.add_apply, add_apply, sub_add_sub_comm, huD, hvD] using hsumD
end ActualMetric

private theorem pairing_mass_eq_trace (g : SmoothMetric M) (U V : TracefreeSmooth g) (x : M) :
    tracefreeMassIntegrand g U V x =
      LinearMap.trace ℝ (TangentSpace model x) ((U.1 x).comp (V.1 x)).toLinearMap := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  rw [LinearMap.trace_eq_sum_inner _ (tracefreeBasis g x)]
  apply Finset.sum_congr rfl
  intro i _
  exact U.selfAdjoint g x _ _

private lemma pairing_mass_smooth (g : SmoothMetric M) (U V : TracefreeSmooth g) :
    ContMDiff model 𝓘(ℝ, ℝ) ∞ (tracefreeMassIntegrand g U V) := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  rw [show tracefreeMassIntegrand g U V = fun x ↦ LinearMap.trace ℝ (TangentSpace model x)
      ((U.1 x).comp (V.1 x)).toLinearMap from funext (pairing_mass_eq_trace g U V)]
  exact fun x ↦ contMDiffAt_trace_endomorphism _
    (pairing_hom_comp_smooth U.1 V.1 (U.1.contMDiff x) (V.1.contMDiff x))

private lemma pairing_divergence_continuous (g : SmoothMetric M) (U V : TracefreeSmooth g) :
    Continuous (tracefreeDivergenceIntegrand g U V) := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hc : ContMDiff model 𝓘(ℝ, ℝ) ∞ (tracefreeDivergenceIntegrand g U V) := by
    intro x
    exact (endomorphismDivergence_contMDiffAt U.1 (U.1.contMDiff x)).inner_bundle
      (endomorphismDivergence_contMDiffAt V.1 (V.1.contMDiff x))
  exact hc.continuous

private lemma pairing_derivative_diagonal_continuous [T2Space M]
    (g : SmoothMetric M) (U : TracefreeSmooth g) :
    Continuous (tracefreeDerivativeIntegrand g U U) := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let f : M → ℝ := fun x ↦ LinearMap.trace ℝ (TangentSpace model x)
    ((U.1 x).comp (U.1 x)).toLinearMap
  let V : ∀ x : M, TangentSpace model x := fun x ↦ U.1 x (endomorphismDivergence U.1 x)
  have hf : ContMDiff model 𝓘(ℝ, ℝ) ∞ f := fun x ↦ contMDiffAt_trace_endomorphism _
    (pairing_hom_comp_smooth U.1 U.1 (U.1.contMDiff x) (U.1.contMDiff x))
  have hdiv : ContMDiff model model.tangent ∞
      (fun x ↦ (endomorphismDivergence U.1 x : TangentBundle model M)) :=
    fun x ↦ endomorphismDivergence_contMDiffAt U.1 (U.1.contMDiff x)
  have hV : ContMDiff model model.tangent ∞ (fun x ↦ (V x : TangentBundle model M)) :=
    U.1.contMDiff.clm_bundle_apply hdiv
  have hVL : Continuous (fun x ↦ LinearMap.trace ℝ (TangentSpace model x)
      (CovariantDerivative.leviCivitaConnection model M V x).toLinearMap) := by
    have hc : ContMDiff model 𝓘(ℝ, ℝ) ∞
        (fun x ↦ LinearMap.trace ℝ (TangentSpace model x)
          (CovariantDerivative.leviCivitaConnection model M V x).toLinearMap) :=
      fun x ↦ contMDiffAt_trace_endomorphism _ (leviCivita_hom_contMDiffAt V (hV x))
    exact hc.continuous
  have hL := (laplacian_contMDiff f hf).continuous
  have hK := gaussianCurvature_contMDiff.continuous.mul hf.continuous
  have hD := pairing_divergence_continuous g U U
  have hsum := (((hD.const_mul 2).add (hL.const_mul (1 / 2 : ℝ))).sub
    (hK.const_mul 2)).sub (hVL.const_mul 2)
  apply hsum.congr
  intro x
  have hp := tracefree_endomorphism_pointwise_identity U.1 U.1.contMDiff
    (U.selfAdjoint g) (U.trace_zero g) x (tracefreeBasis g x)
  have hm := pairing_mass_eq_trace g U U x
  simp only [tracefreeMassIntegrand, tracefreeDerivativeIntegrand, tracefreeDivergenceIntegrand,
    real_inner_self_eq_norm_sq] at *
  dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, f, V] at *
  rw [hm] at hp
  linarith

private lemma pairing_derivative_polarization (g : SmoothMetric M)
    (U V : TracefreeSmooth g) (x : M) :
    tracefreeDerivativeIntegrand g U V x = (1 / 2 : ℝ) *
      (tracefreeDerivativeIntegrand g (U + V) (U + V) x -
        tracefreeDerivativeIntegrand g U U x - tracefreeDerivativeIntegrand g V V x) := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hd := pairing_derivative_add U.1 V.1 U.1.contMDiff V.1.contMDiff x
  change endomorphismDerivative (fun y ↦ U.1 y + V.1 y) x = _ at hd
  have he : tracefreeDerivativeIntegrand g (U + V) (U + V) x =
      tracefreeDerivativeIntegrand g U U x + 2 * tracefreeDerivativeIntegrand g U V x +
      tracefreeDerivativeIntegrand g V V x := by
    unfold tracefreeDerivativeIntegrand
    change (∑ i, ∑ j, inner ℝ
      (endomorphismDerivative (fun y ↦ U.1 y + V.1 y) x _ _)
      (endomorphismDerivative (fun y ↦ U.1 y + V.1 y) x _ _)) = _
    rw [hd]
    simp only [add_apply, inner_add_left, inner_add_right, Finset.sum_add_distrib]
    have hc : (∑ i, ∑ j, inner ℝ
        (endomorphismDerivative V.1 x (tracefreeBasis g x i) (tracefreeBasis g x j))
        (endomorphismDerivative U.1 x (tracefreeBasis g x i) (tracefreeBasis g x j))) =
        ∑ i, ∑ j, inner ℝ
        (endomorphismDerivative U.1 x (tracefreeBasis g x i) (tracefreeBasis g x j))
        (endomorphismDerivative V.1 x (tracefreeBasis g x i) (tracefreeBasis g x j)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact real_inner_comm _ _
    rw [hc]
    ring
  linarith

private lemma pairing_derivative_continuous [T2Space M]
    (g : SmoothMetric M) (U V : TracefreeSmooth g) :
    Continuous (tracefreeDerivativeIntegrand g U V) := by
  have h := (((pairing_derivative_diagonal_continuous g (U + V)).sub
    (pairing_derivative_diagonal_continuous g U)).sub
    (pairing_derivative_diagonal_continuous g V)).const_mul (1 / 2 : ℝ)
  apply h.congr
  intro x
  exact (pairing_derivative_polarization g U V x).symm

/-- All actual smooth tracefree tensor cross-pairings are continuous. -/
theorem tracefreeIntegrand_continuous [T2Space M] (g : SmoothMetric M) (p : TracefreePairingPart)
    (U V : TracefreeSmooth g) : Continuous (tracefreeIntegrand g p U V) := by
  cases p with
  | mass => exact (pairing_mass_smooth g U V).continuous
  | derivative => exact pairing_derivative_continuous g U V
  | divergence => exact pairing_divergence_continuous g U V
  | h1 => exact (pairing_mass_smooth g U V).continuous.add (pairing_derivative_continuous g U V)

/-- Every actual diagonal pairing is a nonnegative sum of metric norm squares. -/
theorem tracefreeIntegrand_nonneg (g : SmoothMetric M) (p : TracefreePairingPart)
    (U : TracefreeSmooth g) (x : M) : 0 ≤ tracefreeIntegrand g p U U x := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  cases p <;> simp only [tracefreeIntegrand, tracefreeMassIntegrand, tracefreeDerivativeIntegrand,
    tracefreeDivergenceIntegrand, Pi.add_apply, real_inner_self_eq_norm_sq]
  all_goals positivity

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

/-- Actual smooth tensor pairings are integrable for the genuine compact-surface volume. -/
theorem tracefreeIntegrand_integrable (g : SmoothMetric M) (p : TracefreePairingPart)
    (U V : TracefreeSmooth g) : Integrable (tracefreeIntegrand g p U V) (riemannianVolume g) :=
  (tracefreeIntegrand_continuous g p U V).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The square root of every actual smooth tensor diagonal belongs to scalar L2. -/
theorem tracefreeIntegrand_sqrt_memLp (g : SmoothMetric M) (p : TracefreePairingPart)
    (U : TracefreeSmooth g) :
    MemLp (fun x ↦ Real.sqrt (tracefreeIntegrand g p U U x)) 2 (riemannianVolume g) :=
  (Real.continuous_sqrt.comp (tracefreeIntegrand_continuous g p U U)).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Exact scalar L2 norm of the square root of the actual native tensor energy. -/
theorem eLpNorm_sqrt_tracefreeIntegrand (g : SmoothMetric M) (p : TracefreePairingPart)
    (U : TracefreeSmooth g) :
    eLpNorm (fun x ↦ Real.sqrt (tracefreeIntegrand g p U U x)) 2 (riemannianVolume g) =
      ENNReal.ofReal ‖(tracefreeSmoothPartEquiv g p).symm U‖ := by
  have h := (tracefreeIntegrand_sqrt_memLp g p U).eLpNorm_eq_integral_rpow_norm
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  have heq : (fun x ↦ ‖Real.sqrt (tracefreeIntegrand g p U U x)‖ ^ (2 : ℝ)) =
      tracefreeIntegrand g p U U := by
    funext x
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.rpow_two,
      Real.sq_sqrt (tracefreeIntegrand_nonneg g p U x)]
  have hpair : (∫ x, tracefreeIntegrand g p U U x ∂riemannianVolume g) =
      ‖(tracefreeSmoothPartEquiv g p).symm U‖ ^ 2 := by
    exact (tracefreeSmoothPart_norm_sq g p ((tracefreeSmoothPartEquiv g p).symm U)).symm
  simp only [ENNReal.toReal_ofNat] at h
  rw [heq, hpair, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num,
    ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)] at h
  exact h

end CriticalPoint
