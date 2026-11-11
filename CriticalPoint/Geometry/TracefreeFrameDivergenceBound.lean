module

public import CriticalPoint.Geometry.TracefreeFrameLocalForm
import CriticalPoint.Geometry.MetricChartUniformBounds

/-!
# Native divergence controlled by smooth tracefree frame components

For the original smooth metric on a compact Hausdorff smooth Borel surface,
fix a chart and a compact subset of its actual target. One positive constant,
chosen before the smooth symmetric tracefree tensor, bounds its native
Levi-Civita divergence by the sum of the absolute frame components and the
Euclidean norms of their scalar gradients. The components and gradients are
exactly those published in `TracefreeFrameLocalForm`; no tensor equation or
component estimate is assumed.

Pair the actual divergence with an arbitrary tangent vector and conjugate its
defining derivative/output trace through the canonical tangent trivialization.
Cauchy--Schwarz bounds this trace by the coordinate covariant-derivative matrix
norms times the coordinate norm of the vector. The genuine metric quadratic
lower bound controls that vector norm uniformly on the compact set. Actual
Levi-Civita frame reconstruction expresses each derivative matrix as the sum
of a scalar derivative times a frame matrix and a scalar component times a
covariant frame derivative. Their smoothness gives uniform compact bounds.
Testing the trace pairing on the divergence itself yields its original metric
norm, without identifying the tangent trivialization with an isometry.

This supplies the geometric C1-to-divergence comparison in Gu--Yau,
`critical-points.pdf`, Theorem 3.6, p. 11, after the elliptic and Sobolev
estimates for the smooth dual tensor. The quantitative PDE estimate and its
global finite-chart assembly are separate consumers. All tangent norms and
operators use the exact Riemannian bundle instance induced by the given metric.
-/

public section

open Bundle ContinuousLinearMap Set
open scoped Manifold ContDiff Topology BigOperators
noncomputable section
namespace CriticalPoint

local instance tracefreeFrameDivergenceEndNormedAddCommGroup :
    NormedAddCommGroup (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance tracefreeFrameDivergenceEndNormedSpace :
    NormedSpace ℝ (Plane →L[ℝ] Plane) :=
  ContinuousLinearMap.toNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

private theorem native_divergence_le_chart (g : SmoothMetric M) (p : M)
    (S : TracefreeSmooth g) {z : Plane} (hz : z ∈ (extChartAt model p).target) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
    let x := (extChartAt model p).symm z
    ‖endomorphismDivergence S.1 x‖ ≤ ‖τ.continuousLinearMapAt ℝ x‖ *
      ∑ a : Fin 2, ‖endomorphismCoordinate p
        (fun y ↦ endomorphismDerivative S.1 y (coordinateFrame p a y)) z‖ := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  let x := (extChartAt model p).symm z
  have hx : x ∈ τ.baseSet := by
    simpa only [τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt model p).map_target hz
  let e := τ.continuousLinearEquivAt ℝ x hx
  let D (a : Fin 2) := endomorphismCoordinate p
    (fun y ↦ endomorphismDerivative S.1 y (coordinateFrame p a y)) z
  have hD (a : Fin 2) (v : TangentSpace model x) :
      e (endomorphismDerivative S.1 x (e.symm (EuclideanSpace.single a 1)) v) =
        D a (e v) := by
    dsimp only [D, endomorphismCoordinate]
    rw [inCoordinates_eq hx hx]
    change _ = e (endomorphismDerivative S.1 x (coordinateFrame p a x) (e.symm (e v)))
    rw [coordinateFrame, ← τ.symm_continuousLinearEquivAt_eq hx]
    change e (endomorphismDerivative S.1 x (e.symm (EuclideanSpace.single a 1)) v) =
      e (endomorphismDerivative S.1 x (e.symm (EuclideanSpace.single a 1))
        (e.symm (e v)))
    rw [e.symm_apply_apply]
  have hpair (v : TangentSpace model x) :
      |inner ℝ (endomorphismDivergence S.1 x) v| ≤
        (∑ a : Fin 2, ‖D a‖) * ‖e v‖ := by
    rw [inner_endomorphismDivergence]
    let L := (endomorphismDerivative S.1 x).flip v
    change |LinearMap.trace ℝ (TangentSpace model x) L.toLinearMap| ≤ _
    rw [← LinearMap.trace_conj' L.toLinearMap e.toLinearEquiv,
      LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 2) ℝ)]
    rw [← Real.norm_eq_abs]
    simp only [EuclideanSpace.basisFun_apply, LinearEquiv.conj_apply_apply,
      ContinuousLinearEquiv.coe_toLinearEquiv, ContinuousLinearMap.coe_coe,
      ContinuousLinearEquiv.coe_symm_toLinearEquiv, L, flip_apply]
    change ‖∑ a : Fin 2, inner ℝ (EuclideanSpace.single a 1)
      (e (endomorphismDerivative S.1 x (e.symm (EuclideanSpace.single a 1)) v))‖ ≤ _
    simp_rw [hD]
    calc
      _ ≤ ∑ a : Fin 2, ‖inner ℝ (EuclideanSpace.single a 1) (D a (e v))‖ :=
        norm_sum_le _ _
      _ ≤ ∑ a : Fin 2, ‖D a‖ * ‖e v‖ := by
        apply Finset.sum_le_sum
        intro a _
        calc
          _ ≤ ‖EuclideanSpace.single a (1 : ℝ)‖ * ‖D a (e v)‖ :=
            norm_inner_le_norm _ _
          _ = ‖D a (e v)‖ := by simp
          _ ≤ _ := (D a).le_opNorm _
      _ = _ := (Finset.sum_mul ..).symm
  let d := endomorphismDivergence S.1 x
  have h := (hpair d).trans (mul_le_mul_of_nonneg_left
    ((e : TangentSpace model x →L[ℝ] Plane).le_opNorm d)
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at h
  have hnorm : ‖d‖ ≤ ‖(e : TangentSpace model x →L[ℝ] Plane)‖ * ∑ a, ‖D a‖ := by
    by_cases hd : ‖d‖ = 0
    · rw [hd]
      positivity
    · have hpos := lt_of_le_of_ne (norm_nonneg d) (Ne.symm hd)
      apply (mul_le_mul_iff_left₀ hpos).mp
      nlinarith [h]
  simpa only [d, D, e, Trivialization.coe_continuousLinearEquivAt_eq'] using hnorm

private theorem frame_derivative_bound (g : SmoothMetric M) (p : M)
    (S : TracefreeSmooth g) {z : Plane} (hz : z ∈ (extChartAt model p).target)
    {A : ℝ}
    (hT : ∀ i : Fin 2, ‖tracefreeChartFrameMatrix g p i z‖ ≤ A)
    (hD : ∀ i a : Fin 2, ‖tracefreeChartFrameDerivative g p i a z‖ ≤ A) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∀ a : Fin 2,
      ‖endomorphismCoordinate p
        (fun y ↦ endomorphismDerivative S.1 y (coordinateFrame p a y)) z‖ ≤
      A * ∑ i : Fin 2,
        (‖tracefreeChartComponent g p i (endomorphismCoordinate p S.1) z‖ +
          ‖(InnerProductSpace.toDual ℝ Plane).symm
            (fderiv ℝ (tracefreeChartComponent g p i (endomorphismCoordinate p S.1)) z)‖) := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro a
  let u := fun i ↦ tracefreeChartComponent g p i (endomorphismCoordinate p S.1)
  have hgrad (i : Fin 2) : ‖fderiv ℝ (u i) z (EuclideanSpace.single a 1)‖ ≤
      ‖(InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ (u i) z)‖ := by
    rw [← InnerProductSpace.toDual_symm_apply]
    simpa using norm_inner_le_norm (𝕜 := ℝ)
      ((InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ (u i) z))
      (EuclideanSpace.single a 1)
  rw [tracefreeChartFrameDerivative_reconstruct g p S a hz]
  calc
    _ ≤ ∑ i : Fin 2,
        ‖fderiv ℝ (u i) z (EuclideanSpace.single a 1) • tracefreeChartFrameMatrix g p i z +
          u i z • tracefreeChartFrameDerivative g p i a z‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin 2, A * (‖u i z‖ +
        ‖(InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ (u i) z)‖) := by
      apply Finset.sum_le_sum
      intro i _
      calc
        _ ≤ ‖fderiv ℝ (u i) z (EuclideanSpace.single a 1) • tracefreeChartFrameMatrix g p i z‖ +
            ‖u i z • tracefreeChartFrameDerivative g p i a z‖ := norm_add_le _ _
        _ = ‖fderiv ℝ (u i) z (EuclideanSpace.single a 1)‖ * ‖tracefreeChartFrameMatrix g p i z‖ +
            ‖u i z‖ * ‖tracefreeChartFrameDerivative g p i a z‖ := by
          rw [norm_smul, norm_smul]
        _ ≤ ‖(InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ (u i) z)‖ * A +
            ‖u i z‖ * A := by
          gcongr
          · exact hgrad i
          · exact hT i
          · exact hD i a
        _ = _ := by ring
    _ = _ := (Finset.mul_sum ..).symm

/-- A metric-and-chart constant on a compact chart set controls the original
divergence by the actual smooth STF components and their scalar gradients. -/
theorem exists_tracefree_frame_divergence_bound
    [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    (g : SmoothMetric M) (p : M)
    (K : Set Plane) (hK : IsCompact K) (hU : K ⊆ (extChartAt model p).target) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ C : ℝ, 0 < C ∧ ∀ (S : TracefreeSmooth g) (z : Plane), z ∈ K →
      ‖endomorphismDivergence S.1 ((extChartAt model p).symm z)‖ ≤
        C * ∑ i : Fin 2,
          (‖TracefreeDualChartContract.smoothComponent g p S i z‖ +
           ‖TracefreeDualChartContract.smoothGradient g p S i z‖) := by
  let _metric : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hTc : ContinuousOn (fun z ↦ fun i : Fin 2 ↦ tracefreeChartFrameMatrix g p i z) K :=
    continuousOn_pi.mpr fun i ↦ (tracefreeChartFrameMatrix_contDiffOn g p i).continuousOn.mono hU
  have hDc : ContinuousOn
      (fun z ↦ fun i a : Fin 2 ↦ tracefreeChartFrameDerivative g p i a z) K :=
    continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun a ↦
      (tracefreeChartFrameDerivative_contDiffOn g p i a).continuousOn.mono hU
  obtain ⟨T, hT⟩ := hK.exists_bound_of_continuousOn hTc
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn hDc
  let A := |T| + |D| + 1
  have hA : 0 < A := by dsimp [A]; positivity
  obtain ⟨c, C, hc, _, hmetric⟩ := exists_metricChart_uniformBounds g p K hK hU
  let B := Real.sqrt c⁻¹
  have hB : 0 < B := Real.sqrt_pos.mpr (inv_pos.mpr hc)
  refine ⟨2 * B * A, by positivity, ?_⟩
  intro S z hz
  let τ := trivializationAt Plane (TangentSpace model : M → Type _) p
  let x := (extChartAt model p).symm z
  have hx : x ∈ τ.baseSet := by
    simpa only [τ, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt model p).map_target (hU hz)
  let e := τ.continuousLinearEquivAt ℝ x hx
  have he : ‖τ.continuousLinearMapAt ℝ x‖ ≤ B := by
    apply ContinuousLinearMap.opNorm_le_bound _ hB.le
    intro v
    have hlow := ((hmetric z hz).2.2 (e v)).1
    change c * ‖e v‖ ^ 2 ≤ inner ℝ (τ.symmL ℝ x (e v)) (τ.symmL ℝ x (e v)) at hlow
    rw [← τ.symm_continuousLinearEquivAt_eq hx] at hlow
    change c * ‖e v‖ ^ 2 ≤ inner ℝ (e.symm (e v)) (e.symm (e v)) at hlow
    rw [e.symm_apply_apply, real_inner_self_eq_norm_sq] at hlow
    have hscaled := mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hc.le)
    rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at hscaled
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, show B ^ 2 = c⁻¹ from Real.sq_sqrt (inv_nonneg.mpr hc.le)]
    simpa only [e, Trivialization.coe_continuousLinearEquivAt_eq] using hscaled
  have hTf (i : Fin 2) : ‖tracefreeChartFrameMatrix g p i z‖ ≤ A := by
    have hi := (norm_le_pi_norm (fun i : Fin 2 ↦ tracefreeChartFrameMatrix g p i z) i).trans (hT z hz)
    dsimp [A]
    linarith [le_abs_self T, abs_nonneg D]
  have hDf (i a : Fin 2) : ‖tracefreeChartFrameDerivative g p i a z‖ ≤ A := by
    have hi := (norm_le_pi_norm (fun a : Fin 2 ↦ tracefreeChartFrameDerivative g p i a z) a).trans
      ((norm_le_pi_norm (fun i a : Fin 2 ↦ tracefreeChartFrameDerivative g p i a z) i).trans (hD z hz))
    dsimp [A]
    linarith [le_abs_self D, abs_nonneg T]
  have hderiv := frame_derivative_bound g p S (hU hz) hTf hDf
  let R := ∑ i : Fin 2,
    (‖TracefreeDualChartContract.smoothComponent g p S i z‖ +
      ‖TracefreeDualChartContract.smoothGradient g p S i z‖)
  calc
    _ ≤ ‖τ.continuousLinearMapAt ℝ x‖ * ∑ a : Fin 2,
        ‖endomorphismCoordinate p
          (fun y ↦ endomorphismDerivative S.1 y (coordinateFrame p a y)) z‖ :=
      native_divergence_le_chart g p S (hU hz)
    _ ≤ B * ∑ _a : Fin 2, A * R := by
      gcongr
      exact hderiv _
    _ = (2 * B * A) * R := by simp only [Fin.sum_univ_two]; ring

end CriticalPoint
