module

public import CriticalPoint.Geometry.MetricDensity
import CriticalPoint.Geometry.MetricComponentSmoothness
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform comparison of the actual metric in a compact chart region

On any compact subset of a genuine chart target, one positive lower constant
and one finite upper constant bound both the actual metric density and the
given metric's quadratic form on the canonical inverse tangent trivialization,
relative to the Euclidean coordinate norm squared. The original metric, tangent
module structures, and canonical chart are unchanged. Neither compactness or
Hausdorffness of the whole manifold, nonemptiness of the compact set, a supplied
normalization, nor an isometric-chart assumption is required.

The native inverse-chart derivative formula identifies the true canonical
frame with the coordinate metric components. Finite basis expansion gives
joint continuity of its quadratic form. Genuine inverse-chart injectivity and
positive definiteness make it strictly positive on the compact product with
the unit sphere. Compact extrema and degree-two homogeneity give the vector
bounds. The proved positive smooth density supplies its own compact bounds;
minima and maxima combine the constants. For the empty set take both constants
one. Source: the chartwise metric/Euclidean comparison needed for Gu–Yau's
Sobolev localization and compactness argument, §4. No Sobolev compactness or
final surface theorem is asserted here.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

open Bundle Set Metric
open scoped Manifold ContDiff Topology

noncomputable section
namespace CriticalPoint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

private lemma chartUniform_frame_eq_inverseChart (p : M) (v : Plane) {z : Plane}
    (hz : z ∈ (extChartAt model p).target) :
    (trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ
        ((extChartAt model p).symm z) v =
      mfderiv model model (extChartAt model p).symm z
        ((NormedSpace.fromTangentSpace z).symm v) := by
  have hx : (extChartAt model p).symm z ∈ (chartAt Plane p).source := by
    simpa only [extChartAt_source] using (extChartAt model p).map_target hz
  have h := congrArg
    (fun L : Plane →L[ℝ] TangentSpace model ((extChartAt model p).symm z) ↦ L v)
    (TangentBundle.symmL_trivializationAt (I := model) hx)
  change (trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ
      ((extChartAt model p).symm z) v =
    mfderivWithin model model (extChartAt model p).symm (Set.range model)
      (extChartAt model p ((extChartAt model p).symm z))
      ((NormedSpace.fromTangentSpace (extChartAt model p ((extChartAt model p).symm z))).symm v)
    at h
  rw [(extChartAt model p).right_inv hz] at h
  simpa [model] using h

private def chartUniform_quadratic (g : SmoothMetric M) (p : M) (z v : Plane) : ℝ :=
  g.inner ((extChartAt model p).symm z)
    ((trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ
      ((extChartAt model p).symm z) v)
    ((trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ
      ((extChartAt model p).symm z) v)

private lemma chartUniform_quadratic_coordinates (g : SmoothMetric M) (p : M)
    {z : Plane} (hz : z ∈ (extChartAt model p).target) (v : Plane) :
    chartUniform_quadratic g p z v =
      ∑ i : Fin 2, ∑ j : Fin 2, v i * v j * metricComponent g p i j z := by
  unfold chartUniform_quadratic
  rw [chartUniform_frame_eq_inverseChart p v hz]
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  conv_lhs => rw [← b.sum_repr v]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum,
    b, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
  simp only [metricComponent, mul_assoc]
  apply Finset.sum_congr rfl
  intro i _hi
  apply Finset.sum_congr rfl
  intro j _hj
  exact congrArg (fun t : ℝ ↦ v i * (v j * t)) (g.symm _ _ _)

private lemma chartUniform_quadratic_continuousOn (g : SmoothMetric M) (p : M)
    {K : Set Plane} (hU : K ⊆ (extChartAt model p).target) :
    ContinuousOn (fun x : Plane × Plane ↦ chartUniform_quadratic g p x.1 x.2)
      (K ×ˢ sphere (0 : Plane) 1) := by
  have hsum : ContinuousOn
      (fun x : Plane × Plane ↦ ∑ i : Fin 2, ∑ j : Fin 2,
        x.2 i * x.2 j * metricComponent g p i j x.1)
      (K ×ˢ sphere (0 : Plane) 1) := by
    apply continuousOn_finsetSum
    intro i _hi
    apply continuousOn_finsetSum
    intro j _hj
    have hi : Continuous (fun x : Plane × Plane ↦ x.2 i) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).comp continuous_snd
    have hj : Continuous (fun x : Plane × Plane ↦ x.2 j) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) j).comp continuous_snd
    exact (hi.mul hj).continuousOn.mul
      ((metricComponent_contDiffOn g p i j).continuousOn.comp continuous_fst.continuousOn
        (fun x hx ↦ hU hx.1))
  exact hsum.congr (fun x hx ↦ chartUniform_quadratic_coordinates g p (hU hx.1) x.2)

private lemma chartUniform_quadratic_pos (g : SmoothMetric M) (p : M)
    {z v : Plane} (hz : z ∈ (extChartAt model p).target) (hv : v ≠ 0) :
    0 < chartUniform_quadratic g p z v := by
  unfold chartUniform_quadratic
  rw [chartUniform_frame_eq_inverseChart p v hz]
  apply g.pos
  have hD : (mfderiv model model (extChartAt model p).symm z).IsInvertible := by
    simpa [model] using (isInvertible_mfderivWithin_extChartAt_symm (I := model) hz)
  intro hzero
  apply hv
  apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.injective
  apply hD.bijective.1
  simpa only [map_zero] using hzero

private lemma chartUniform_quadratic_smul (g : SmoothMetric M) (p : M)
    (z v : Plane) (a : ℝ) :
    chartUniform_quadratic g p z (a • v) = a ^ 2 * chartUniform_quadratic g p z v := by
  simp only [chartUniform_quadratic, map_smul, smul_apply, smul_eq_mul, pow_two]
  ring

/-- The actual density and metric quadratic form are uniformly comparable with
Euclidean coordinates on any compact subset of the genuine chart target. -/
theorem exists_metricChart_uniformBounds (g : SmoothMetric M) (p : M) (K : Set Plane)
    (hK : IsCompact K) (hU : K ⊆ (extChartAt model p).target) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ z ∈ K,
      c ≤ metricDensity g p z ∧ metricDensity g p z ≤ C ∧
      ∀ v : Plane,
        c * ‖v‖ ^ 2 ≤ g.inner ((extChartAt model p).symm z)
          ((trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ
            ((extChartAt model p).symm z) v)
          ((trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ
            ((extChartAt model p).symm z) v) ∧
        g.inner ((extChartAt model p).symm z)
          ((trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ
            ((extChartAt model p).symm z) v)
          ((trivializationAt Plane (TangentSpace model : M → Type _) p).symmL ℝ
            ((extChartAt model p).symm z) v) ≤ C * ‖v‖ ^ 2 := by
  by_cases hempty : K = ∅
  · subst K
    exact ⟨1, 1, zero_lt_one, le_rfl, by simp⟩
  have hρ := metricDensity_pos_and_contDiffOn g p
  have hρcont : ContinuousOn (metricDensity g p) K := hρ.2.continuousOn.mono hU
  obtain ⟨cρ, hcρ, hρlower⟩ := hK.exists_forall_le' hρcont
    (fun z hz ↦ hρ.1 z (hU hz))
  obtain ⟨Cρ, hρupper⟩ := hK.exists_bound_of_continuousOn hρcont
  let Q : Plane × Plane → ℝ := fun x ↦ chartUniform_quadratic g p x.1 x.2
  have hS : IsCompact (K ×ˢ sphere (0 : Plane) 1) := hK.prod (isCompact_sphere _ _)
  have hQcont : ContinuousOn Q (K ×ˢ sphere (0 : Plane) 1) :=
    chartUniform_quadratic_continuousOn g p hU
  have hQpos : ∀ x ∈ K ×ˢ sphere (0 : Plane) 1, 0 < Q x := by
    intro x hx
    have hn : ‖x.2‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hx.2
    exact chartUniform_quadratic_pos g p (hU hx.1)
      (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero))
  obtain ⟨cQ, hcQ, hQlower⟩ := hS.exists_forall_le' hQcont hQpos
  obtain ⟨CQ, hQupper⟩ := hS.exists_bound_of_continuousOn hQcont
  let c : ℝ := min cρ cQ
  let C : ℝ := max c (max Cρ CQ)
  have hc : 0 < c := lt_min hcρ hcQ
  have hccρ : c ≤ cρ := min_le_left _ _
  have hccQ : c ≤ cQ := min_le_right _ _
  have hCρC : Cρ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCQC : CQ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨c, C, hc, le_max_left _ _, ?_⟩
  intro z hz
  refine ⟨hccρ.trans (hρlower z hz),
    ((le_abs_self _).trans (hρupper z hz)).trans hCρC, ?_⟩
  intro v
  change c * ‖v‖ ^ 2 ≤ chartUniform_quadratic g p z v ∧
    chartUniform_quadratic g p z v ≤ C * ‖v‖ ^ 2
  by_cases hv : v = 0
  · subst v
    have hzero : chartUniform_quadratic g p z 0 = 0 := by
      simp only [chartUniform_quadratic, map_zero]
    rw [hzero, norm_zero, zero_pow (by decide : 2 ≠ (0 : ℕ)), mul_zero, mul_zero]
    exact ⟨le_rfl, le_rfl⟩
  let u : Plane := ‖v‖⁻¹ • v
  have hu : u ∈ sphere (0 : Plane) 1 := by
    rw [mem_sphere, dist_zero_right]
    simp only [u, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hrepr : ‖v‖ • u = v := by
    simp only [u, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]
  have hQrepr : chartUniform_quadratic g p z v =
      ‖v‖ ^ 2 * chartUniform_quadratic g p z u := by
    conv_lhs => rw [← hrepr]
    exact chartUniform_quadratic_smul g p z u ‖v‖
  have hl : c ≤ chartUniform_quadratic g p z u := hccQ.trans (hQlower (z, u) ⟨hz, hu⟩)
  have hh : chartUniform_quadratic g p z u ≤ C :=
    ((le_abs_self _).trans (hQupper (z, u) ⟨hz, hu⟩)).trans hCQC
  rw [hQrepr]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hl (sq_nonneg ‖v‖)]
  · nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg ‖v‖)]

end CriticalPoint
