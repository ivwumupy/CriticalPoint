module

public import CriticalPoint.Analysis.FrozenCoefficientGradientEstimate
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Frozen-coefficient gradient estimates for every real exponent above two

For every real `q > 2`, positive `c`, `L`, `R`, and nonnegative `D`, one positive
constant bounds the actual gradient of each compactly supported `C²` real
function on the complex plane by its coefficient-Hessian contraction in native
`Lq` plus its Hessian in native `L²`. The constant is chosen before the symmetric
`C¹` coefficient field and the function. Coercivity and the coefficient and
actual derivative bounds hold on the closed ball containing both the support
and the evaluation point.

This generalizes the compact scalar estimate in `FrozenCoefficientGradientEstimate`.
At the evaluation point, `exists_positive_operator_factor` constructs a factor
of the actual coefficient, and `gradient_eq_anisotropic_newtonian_integral`
represents the actual gradient. The mean-value bound on coefficient differences
cancels the inverse-distance singularity, leaving the Hessian `L¹` norm, bounded
by finite-volume Cauchy--Schwarz. For the source term, the truncated inverse-norm
kernel belongs to `L^(q/(q-1))` because `q/(q-1) < 2`; translation invariance and
Hölder give a bound uniform in the evaluation point. The factor's norm and
determinant bounds make the final constant depend only on `q`, `c`, `L`, `D`, `R`.
All source and Hessian integrability is derived from continuity and compact support.

Source: Gu--Yau, `critical-points.pdf`, Theorem 3.6, p. 11, the elliptic gradient
estimate for every conjugate exponent above two. This is its compact planar
scalar input; the native-plane transfer, localization, system estimate and
Riemannian tensor assembly are separate consumers.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace ContDiff
noncomputable section
namespace CriticalPoint

private lemma real_complex_coordinates (z : ℂ) : z = z.re • (1 : ℂ) + z.im • Complex.I := by
  simpa only [Complex.real_smul, mul_one] using (Complex.re_add_im z).symm

private lemma real_inner_one (z : ℂ) : inner ℝ z (1 : ℂ) = z.re := by
  simp [real_inner_eq_re_inner, RCLike.inner_apply]

private lemma real_inner_I (z : ℂ) : inner ℝ z Complex.I = z.im := by
  simp [real_inner_eq_re_inner, RCLike.inner_apply]

private lemma adjoint_coordinates_one (T : ℂ →L[ℝ] ℂ) :
    T.adjoint 1 = (T 1).re • (1 : ℂ) + (T Complex.I).re • Complex.I := by
  have h₁ := T.adjoint_inner_left 1 1
  have hI := T.adjoint_inner_left Complex.I 1
  rw [real_inner_one, real_inner_comm _ 1, real_inner_one] at h₁
  rw [real_inner_I, real_inner_comm _ 1, real_inner_one] at hI
  rw [real_complex_coordinates (T.adjoint 1), h₁, hI]

private lemma adjoint_coordinates_I (T : ℂ →L[ℝ] ℂ) :
    T.adjoint Complex.I = (T 1).im • (1 : ℂ) + (T Complex.I).im • Complex.I := by
  have h₁ := T.adjoint_inner_left 1 Complex.I
  have hI := T.adjoint_inner_left Complex.I Complex.I
  rw [real_inner_one, real_inner_comm _ Complex.I, real_inner_I] at h₁
  rw [real_inner_I, real_inner_comm _ Complex.I, real_inner_I] at hI
  rw [real_complex_coordinates (T.adjoint Complex.I), h₁, hI]

private lemma bilinear_coordinate_right (B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (v w : ℂ) :
    B v w = w.re * B v 1 + w.im * B v Complex.I := by
  calc B v w = B v (w.re • (1 : ℂ) + w.im • Complex.I) := by rw [← real_complex_coordinates w]
       _ = _ := by simp only [map_add, map_smul, smul_eq_mul]

private lemma hessian_trace_factor (B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (T : ℂ →L[ℝ] ℂ) :
    B (T (T.adjoint 1)) 1 + B (T (T.adjoint Complex.I)) Complex.I =
      B (T 1) (T 1) + B (T Complex.I) (T Complex.I) := by
  rw [adjoint_coordinates_one, adjoint_coordinates_I,
    bilinear_coordinate_right B (T 1) (T 1),
    bilinear_coordinate_right B (T Complex.I) (T Complex.I)]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  ring


private lemma contraction_bound (B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (A : ℂ →L[ℝ] ℂ) :
    ‖B (A 1) 1 + B (A Complex.I) Complex.I‖ ≤ 2 * ‖B‖ * ‖A‖ := by
  have h (v : ℂ) (hv : ‖v‖ = 1) : ‖B (A v) v‖ ≤ ‖B‖ * ‖A‖ := by
    calc ‖B (A v) v‖ ≤ ‖B‖ * ‖A v‖ * ‖v‖ := B.le_opNorm₂ _ _
         _ ≤ ‖B‖ * (‖A‖ * ‖v‖) * ‖v‖ := by gcongr; exact A.le_opNorm v
         _ = _ := by rw [hv]; ring
  calc ‖B (A 1) 1 + B (A Complex.I) Complex.I‖ ≤
      ‖B (A 1) 1‖ + ‖B (A Complex.I) Complex.I‖ := norm_add_le _ _
       _ ≤ ‖B‖ * ‖A‖ + ‖B‖ * ‖A‖ := add_le_add (h 1 norm_one) (h Complex.I Complex.norm_I)
       _ = _ := by ring

private lemma anisotropic_difference_bound (u : ℂ → ℝ) (A : ℂ → ℂ →L[ℝ] ℂ)
    (T : ℂ ≃L[ℝ] ℂ) (x : ℂ)
    (hA : A x = T.toContinuousLinearMap.comp T.toContinuousLinearMap.adjoint) (y : ℂ) :
    ‖anisotropicLaplacian T u y - coefficientLaplacian A u y‖ ≤
      2 * ‖fderiv ℝ (fderiv ℝ u) y‖ * ‖A x - A y‖ := by
  have he : anisotropicLaplacian T u y - coefficientLaplacian A u y =
      fderiv ℝ (fderiv ℝ u) y ((A x - A y) 1) 1 +
        fderiv ℝ (fderiv ℝ u) y ((A x - A y) Complex.I) Complex.I := by
    rw [hA]
    dsimp only [anisotropicLaplacian, coefficientLaplacian]
    have ht := hessian_trace_factor (fderiv ℝ (fderiv ℝ u) y) T.toContinuousLinearMap
    simp only [ContinuousLinearEquiv.coe_coe] at ht
    rw [← ht]
    simp only [ContinuousLinearMap.comp_apply, sub_apply, map_sub, ContinuousLinearEquiv.coe_coe]
    ring
  rw [he]
  exact contraction_bound _ _

private lemma coefficient_lipschitz {A : ℂ → ℂ →L[ℝ] ℂ} (hA : ContDiff ℝ 1 A)
    {R D : ℝ} (hD : ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖fderiv ℝ A z‖ ≤ D)
    {x y : ℂ} (hx : x ∈ Metric.closedBall (0 : ℂ) R)
    (hy : y ∈ Metric.closedBall (0 : ℂ) R) : ‖A x - A y‖ ≤ D * ‖x - y‖ := by
  exact (convex_closedBall (0 : ℂ) R).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hA.differentiable (by norm_num) z) hD hy hx


private lemma anisotropic_kernel_bound (T : ℂ ≃L[ℝ] ℂ) (z : ℂ) :
    ‖anisotropicNewtonianKernel T z‖ ≤
      (‖T.symm.toContinuousLinearMap‖ * ‖T.toContinuousLinearMap‖) * ‖z‖⁻¹ := by
  by_cases hz : z = 0
  · simp [hz, anisotropicNewtonianKernel, planarNewtonianGradientKernel]
  have hzt : T.symm z ≠ 0 := by simpa using hz
  have ht : ‖z‖ ≤ ‖T.toContinuousLinearMap‖ * ‖T.symm z‖ := by
    simpa using T.toContinuousLinearMap.le_opNorm (T.symm z)
  have hinv : ‖T.symm z‖⁻¹ ≤ ‖T.toContinuousLinearMap‖ * ‖z‖⁻¹ := by
    rw [← one_div, ← div_eq_mul_inv]
    apply (div_le_div_iff₀ (norm_pos_iff.mpr hzt) (norm_pos_iff.mpr hz)).mpr
    simpa [mul_comm] using ht
  calc ‖anisotropicNewtonianKernel T z‖ ≤
      ‖T.symm.toContinuousLinearMap.adjoint‖ * ‖planarNewtonianGradientKernel (T.symm z)‖ :=
        T.symm.toContinuousLinearMap.adjoint.le_opNorm _
       _ ≤ ‖T.symm.toContinuousLinearMap‖ * ‖T.symm z‖⁻¹ := by
         rw [LinearIsometryEquiv.norm_map]
         gcongr
         exact norm_planarNewtonianGradientKernel_le _
       _ ≤ ‖T.symm.toContinuousLinearMap‖ * (‖T.toContinuousLinearMap‖ * ‖z‖⁻¹) := by
         gcongr
       _ = _ := by ring

private def truncatedInverseNorm (R : ℝ) (z : ℂ) : ℝ :=
  (Metric.ball (0 : ℂ) (3 * R)).indicator (fun w : ℂ ↦ ‖w‖⁻¹) z

private lemma truncatedInverseNorm_nonneg (R : ℝ) (z : ℂ) : 0 ≤ truncatedInverseNorm R z := by
  exact Set.indicator_nonneg (fun z _ ↦ inv_nonneg.mpr (norm_nonneg z)) z

private theorem conjugate_lt_two {q : ℝ} (hq : 2 < q) : q / (q - 1) < 2 := by
  apply (div_lt_iff₀ (by linarith : 0 < q - 1)).mpr
  linarith

private theorem truncatedInverseNorm_memLp {q : ℝ} (hq : 2 < q) (R : ℝ) :
    MemLp (truncatedInverseNorm R) (ENNReal.ofReal (q / (q - 1))) (volume : Measure ℂ) := by
  have hp : 0 < q / (q - 1) := div_pos (by linarith) (by linarith)
  have hm : AEStronglyMeasurable (truncatedInverseNorm R) (volume : Measure ℂ) :=
    (measurable_norm.inv.indicator Metric.isOpen_ball.measurableSet).aestronglyMeasurable
  apply (integrable_norm_rpow_iff hm (ne_of_gt (ENNReal.ofReal_pos.mpr hp))
    ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal hp.le]
  have hi : IntegrableOn (fun z : ℂ ↦ (‖z‖⁻¹) ^ (q / (q - 1)))
      (Metric.ball 0 (3 * R)) := by
    apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := q / (q - 1)) (by norm_num)
      (by simpa only [Complex.finrank_real_complex, Nat.cast_ofNat] using conjugate_lt_two hq)
    · filter_upwards [] with z
      rw [Real.inv_rpow (norm_nonneg z), Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (Real.rpow_nonneg (norm_nonneg z) _)),
        Real.rpow_neg (norm_nonneg z)]
      simp
    · fun_prop
  have hh := hi.integrable_indicator Metric.isOpen_ball.measurableSet
  convert hh using 1
  funext z
  by_cases hz : z ∈ Metric.ball (0 : ℂ) (3 * R)
  · simp [truncatedInverseNorm, hz]
  · simp [truncatedInverseNorm, hz, hp.ne']


/- Express the native real Hölder inequality in the same native extended `Lp`
norms used by the public theorem, after proving the required finite membership. -/
private lemma integral_norm_mul_le_nativeLp {p q : ℝ} (hpq : p.HolderConjugate q)
    {f g : ℂ → ℝ} (hf : MemLp f (ENNReal.ofReal p) (volume : Measure ℂ))
    (hg : MemLp g (ENNReal.ofReal q) volume) :
    (∫ y : ℂ, ‖f y‖ * ‖g y‖) ≤
      (eLpNorm f (ENNReal.ofReal p) volume).toReal * (eLpNorm g (ENNReal.ofReal q) volume).toReal := by
  have hf0 : ENNReal.ofReal p ≠ 0 := by exact ne_of_gt (ENNReal.ofReal_pos.mpr hpq.pos)
  have hg0 : ENNReal.ofReal q ≠ 0 := by exact ne_of_gt (ENNReal.ofReal_pos.mpr hpq.symm.pos)
  rw [MemLp.eLpNorm_eq_integral_rpow_norm hf0 ENNReal.ofReal_ne_top hf,
    MemLp.eLpNorm_eq_integral_rpow_norm hg0 ENNReal.ofReal_ne_top hg]
  simp only [ENNReal.toReal_ofReal hpq.nonneg, ENNReal.toReal_ofReal hpq.symm.nonneg]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg (fun y ↦ Real.rpow_nonneg (norm_nonneg _) _)) _),
    ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg (fun y ↦ Real.rpow_nonneg (norm_nonneg _) _)) _)]
  simpa only [one_div] using integral_mul_norm_le_Lp_mul_Lq hpq hf hg

private lemma hessian_norm_memLp {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u) (huc : HasCompactSupport u) :
    MemLp (fun y : ℂ ↦ ‖fderiv ℝ (fderiv ℝ u) y‖) 2 (volume : Measure ℂ) := by
  have hH : Continuous (fderiv ℝ (fderiv ℝ u)) :=
    (hu.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).continuous_fderiv (by norm_num)
  have hHc : HasCompactSupport (fderiv ℝ (fderiv ℝ u)) := (huc.fderiv ℝ).fderiv ℝ
  have hn : Continuous (fun y : ℂ ↦ ‖fderiv ℝ (fderiv ℝ u) y‖) :=
    Continuous.norm (E := (ℂ →L[ℝ] ℂ →L[ℝ] ℝ)) hH
  have hnc : HasCompactSupport (fun y : ℂ ↦ ‖fderiv ℝ (fderiv ℝ u) y‖) :=
    hHc.comp_left (g := fun B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ ↦ ‖B‖) ContinuousLinearMap.opNorm_zero
  exact Continuous.memLp_of_hasCompactSupport (p := (2 : ENNReal)) (μ := (volume : Measure ℂ)) hn hnc

private lemma coefficientLaplacian_memLp (p : ENNReal) {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u)
    (huc : HasCompactSupport u) {A : ℂ → ℂ →L[ℝ] ℂ} (hA : Continuous A) :
    MemLp (coefficientLaplacian A u) p (volume : Measure ℂ) := by
  have hH : Continuous (fderiv ℝ (fderiv ℝ u)) :=
    (hu.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).continuous_fderiv (by norm_num)
  have hc : Continuous (coefficientLaplacian A u) :=
    (hH.clm_apply (hA.clm_apply continuous_const) |>.clm_apply continuous_const).add
      (hH.clm_apply (hA.clm_apply continuous_const) |>.clm_apply continuous_const)
  have hcompact : HasCompactSupport (coefficientLaplacian A u) := by
    apply ((huc.fderiv ℝ).fderiv ℝ).mono
    intro y hy
    contrapose! hy
    have he : fderiv ℝ (fderiv ℝ u) y = 0 := Function.notMem_support.mp hy
    simp [coefficientLaplacian, he]
  exact hc.memLp_of_hasCompactSupport hcompact


private def ballL2Weight (R : ℝ) : ℝ :=
  (eLpNorm ((Metric.closedBall (0 : ℂ) R).indicator (fun _ : ℂ ↦ (1 : ℝ))) 2 (volume : Measure ℂ)).toReal

private lemma hessian_L1_le_L2 {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u) (huc : HasCompactSupport u)
    {R : ℝ} (huR : tsupport u ⊆ Metric.closedBall (0 : ℂ) R) :
    (∫ y : ℂ, ‖fderiv ℝ (fderiv ℝ u) y‖) ≤ ballL2Weight R *
      (eLpNorm (fun y : ℂ ↦ ‖fderiv ℝ (fderiv ℝ u) y‖) 2 (volume : Measure ℂ)).toReal := by
  have hm : MemLp ((Metric.closedBall (0 : ℂ) R).indicator (fun _ : ℂ ↦ (1 : ℝ))) 2 (volume : Measure ℂ) :=
    memLp_indicator_const 2 Metric.isClosed_closedBall.measurableSet.nullMeasurableSet 1
      (Or.inr (measure_closedBall_lt_top.ne))
  have hh := integral_norm_mul_le_nativeLp (by norm_num [Real.holderConjugate_iff] : (2 : ℝ).HolderConjugate 2)
    (by simpa using hm) (by simpa using hessian_norm_memLp hu huc)
  have he : (∫ y : ℂ, ‖(Metric.closedBall (0 : ℂ) R).indicator (fun _ : ℂ ↦ (1 : ℝ)) y‖ *
      ‖‖fderiv ℝ (fderiv ℝ u) y‖‖) = ∫ y : ℂ, ‖fderiv ℝ (fderiv ℝ u) y‖ := by
    apply integral_congr_ae
    filter_upwards [] with y
    by_cases hy : y ∈ Metric.closedBall (0 : ℂ) R
    · simp only [Set.indicator_of_mem hy, norm_one, one_mul,
        Real.norm_of_nonneg (ContinuousLinearMap.opNorm_nonneg _)]
    · have hs : Function.support (fderiv ℝ (fderiv ℝ u)) ⊆ Metric.closedBall (0 : ℂ) R :=
        (support_fderiv_subset ℝ).trans ((tsupport_fderiv_subset ℝ).trans huR)
      have hz : fderiv ℝ (fderiv ℝ u) y = 0 := Function.notMem_support.mp (fun h ↦ hy (hs h))
      simp [hy, hz, ContinuousLinearMap.opNorm_zero]
  simpa only [he, ENNReal.ofReal_ofNat, ballL2Weight] using hh

private lemma shifted_profile_memLp {q : ℝ} (hq : 2 < q) (R : ℝ) (x : ℂ) :
    MemLp (fun y : ℂ ↦ truncatedInverseNorm R (x - y))
      (ENNReal.ofReal (q / (q - 1))) (volume : Measure ℂ) :=
  (truncatedInverseNorm_memLp hq R).comp_measurePreserving (volume.measurePreserving_sub_left x)

private lemma source_profile_bound {q : ℝ} (hq : 2 < q)
    {F : ℂ → ℝ} (hF : MemLp F (ENNReal.ofReal q) (volume : Measure ℂ)) (R : ℝ) (x : ℂ) :
    (∫ y : ℂ, truncatedInverseNorm R (x - y) * ‖F y‖) ≤
      (eLpNorm (truncatedInverseNorm R) (ENNReal.ofReal (q / (q - 1)))
        (volume : Measure ℂ)).toReal * (eLpNorm F (ENNReal.ofReal q) volume).toReal := by
  have hpq : (q / (q - 1)).HolderConjugate q :=
    (Real.HolderConjugate.conjExponent (by linarith : 1 < q)).symm
  have hh := integral_norm_mul_le_nativeLp hpq (shifted_profile_memLp hq R x) hF
  have he : eLpNorm (fun y : ℂ ↦ truncatedInverseNorm R (x - y))
      (ENNReal.ofReal (q / (q - 1))) volume =
      eLpNorm (truncatedInverseNorm R) (ENNReal.ofReal (q / (q - 1))) volume :=
    eLpNorm_comp_measurePreserving (truncatedInverseNorm_memLp hq R).aestronglyMeasurable
      (volume.measurePreserving_sub_left x)
  simpa only [Real.norm_of_nonneg (truncatedInverseNorm_nonneg R _), he] using hh

private lemma hessian_norm_integrable {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u) (huc : HasCompactSupport u) :
    Integrable (fun y : ℂ ↦ ‖fderiv ℝ (fderiv ℝ u) y‖) (volume : Measure ℂ) := by
  have hH : Continuous (fderiv ℝ (fderiv ℝ u)) :=
    (hu.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).continuous_fderiv (by norm_num)
  have hn : Continuous (fun y : ℂ ↦ ‖fderiv ℝ (fderiv ℝ u) y‖) :=
    Continuous.norm (E := (ℂ →L[ℝ] ℂ →L[ℝ] ℝ)) hH
  exact hn.integrable_of_hasCompactSupport
    (((huc.fderiv ℝ).fderiv ℝ).comp_left
      (g := fun B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ ↦ ‖B‖) ContinuousLinearMap.opNorm_zero)

/- The only singular step: the actual `C¹` coefficient difference supplies the
exact distance factor that cancels the actual inverse-distance kernel. The center
and the complement of the true Hessian support are treated separately. -/
private lemma frozen_integrand_bound {u : ℂ → ℝ} {A : ℂ → ℂ →L[ℝ] ℂ}
    {R D : ℝ} (hR : 0 < R) (hD : 0 ≤ D)
    (huR : tsupport u ⊆ Metric.closedBall (0 : ℂ) R) (hA : ContDiff ℝ 1 A)
    (hAD : ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖fderiv ℝ A z‖ ≤ D)
    (T : ℂ ≃L[ℝ] ℂ) {x : ℂ} (hx : x ∈ Metric.closedBall (0 : ℂ) R)
    (hfactor : A x = T.toContinuousLinearMap.comp T.toContinuousLinearMap.adjoint) (y : ℂ) :
    ‖anisotropicLaplacian T u y • anisotropicNewtonianKernel T (x - y)‖ ≤
      (‖T.symm.toContinuousLinearMap‖ * ‖T.toContinuousLinearMap‖) *
        (truncatedInverseNorm R (x - y) * ‖coefficientLaplacian A u y‖ +
          2 * D * ‖fderiv ℝ (fderiv ℝ u) y‖) := by
  have hHn : 0 ≤ ‖fderiv ℝ (fderiv ℝ u) y‖ := ContinuousLinearMap.opNorm_nonneg _
  by_cases hy : y ∈ Metric.closedBall (0 : ℂ) R
  · by_cases hz : x - y = 0
    · simp only [hz, anisotropicNewtonianKernel, planarNewtonianGradientKernel, norm_zero,
        zero_pow two_ne_zero, inv_zero, smul_zero, map_zero]
      exact mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (add_nonneg (mul_nonneg (truncatedInverseNorm_nonneg R 0) (norm_nonneg _))
          (mul_nonneg (mul_nonneg (by norm_num) hD) hHn))
    have hxy : x - y ∈ Metric.ball (0 : ℂ) (3 * R) := by
      rw [mem_ball_zero_iff]
      calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
           _ ≤ R + R := add_le_add (mem_closedBall_zero_iff.mp hx) (mem_closedBall_zero_iff.mp hy)
           _ < 3 * R := by linarith
    have hpt : ‖anisotropicLaplacian T u y‖ ≤ ‖coefficientLaplacian A u y‖ +
        2 * ‖fderiv ℝ (fderiv ℝ u) y‖ * (D * ‖x - y‖) := by
      calc ‖anisotropicLaplacian T u y‖ = ‖coefficientLaplacian A u y +
          (anisotropicLaplacian T u y - coefficientLaplacian A u y)‖ := by congr 1; ring
           _ ≤ ‖coefficientLaplacian A u y‖ +
             ‖anisotropicLaplacian T u y - coefficientLaplacian A u y‖ := norm_add_le _ _
           _ ≤ _ := add_le_add le_rfl ((anisotropic_difference_bound u A T x hfactor y).trans
             (mul_le_mul_of_nonneg_left (coefficient_lipschitz hA hAD hx hy) (by positivity)))
    have hn : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    rw [norm_smul]
    calc ‖anisotropicLaplacian T u y‖ * ‖anisotropicNewtonianKernel T (x - y)‖ ≤
        (‖coefficientLaplacian A u y‖ + 2 * ‖fderiv ℝ (fderiv ℝ u) y‖ * (D * ‖x - y‖)) *
          ((‖T.symm.toContinuousLinearMap‖ * ‖T.toContinuousLinearMap‖) * ‖x - y‖⁻¹) := by
            exact mul_le_mul hpt (anisotropic_kernel_bound T _) (norm_nonneg _) (by positivity)
         _ = _ := by
           rw [truncatedInverseNorm, Set.indicator_of_mem hxy]
           field_simp
  · have hs : Function.support (fderiv ℝ (fderiv ℝ u)) ⊆ Metric.closedBall (0 : ℂ) R :=
      (support_fderiv_subset ℝ).trans ((tsupport_fderiv_subset ℝ).trans huR)
    have hz : fderiv ℝ (fderiv ℝ u) y = 0 := Function.notMem_support.mp (fun h ↦ hy (hs h))
    simp only [anisotropicLaplacian, coefficientLaplacian, hz, zero_apply, add_zero, zero_smul,
      norm_zero, mul_zero, add_zero, ContinuousLinearMap.opNorm_zero, le_refl]


private lemma gradient_bound_of_factor {q : ℝ} (hq : 2 < q)
    {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u) (huc : HasCompactSupport u)
    {A : ℂ → ℂ →L[ℝ] ℂ} (hA : ContDiff ℝ 1 A) {R D : ℝ} (hR : 0 < R) (hD : 0 ≤ D)
    (huR : tsupport u ⊆ Metric.closedBall (0 : ℂ) R)
    (hAD : ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖fderiv ℝ A z‖ ≤ D)
    (T : ℂ ≃L[ℝ] ℂ) {x : ℂ} (hx : x ∈ Metric.closedBall (0 : ℂ) R)
    (hfactor : A x = T.toContinuousLinearMap.comp T.toContinuousLinearMap.adjoint) :
    ‖(InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ u x)‖ ≤
      ((2 * Real.pi * |T.toContinuousLinearMap.det|)⁻¹ *
        (‖T.symm.toContinuousLinearMap‖ * ‖T.toContinuousLinearMap‖)) *
      ((eLpNorm (truncatedInverseNorm R) (ENNReal.ofReal (q / (q - 1))) (volume : Measure ℂ)).toReal *
          (eLpNorm (coefficientLaplacian A u) (ENNReal.ofReal q) (volume : Measure ℂ)).toReal +
        2 * D * ballL2Weight R *
          (eLpNorm (fun y : ℂ ↦ ‖fderiv ℝ (fderiv ℝ u) y‖) 2 (volume : Measure ℂ)).toReal) := by
  let M : ℝ := ‖T.symm.toContinuousLinearMap‖ * ‖T.toContinuousLinearMap‖
  let s : ℝ := (2 * Real.pi * |T.toContinuousLinearMap.det|)⁻¹
  have hM : 0 ≤ M := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hs : 0 ≤ s := by dsimp only [s]; positivity
  have hpq : (q / (q - 1)).HolderConjugate q :=
    (Real.HolderConjugate.conjExponent (by linarith : 1 < q)).symm
  let frozenGradientLpHolder : ENNReal.HolderTriple
      (ENNReal.ofReal (q / (q - 1))) (ENNReal.ofReal q) 1 :=
    ⟨by simpa only [inv_one] using hpq.inv_add_inv_ennreal⟩
  have hF := coefficientLaplacian_memLp (ENNReal.ofReal q) hu huc hA.continuous
  have hprod : Integrable (fun y : ℂ ↦ truncatedInverseNorm R (x - y) * ‖coefficientLaplacian A u y‖) :=
    (shifted_profile_memLp hq R x).integrable_mul hF.norm
  have hH := hessian_norm_integrable hu huc
  have hbound : Integrable (fun y : ℂ ↦ M *
      (truncatedInverseNorm R (x - y) * ‖coefficientLaplacian A u y‖ +
        2 * D * ‖fderiv ℝ (fderiv ℝ u) y‖)) :=
    (hprod.add (hH.const_mul (2 * D))).const_mul M
  have hi := norm_integral_le_of_norm_le hbound
    (ae_of_all _ (frozen_integrand_bound hR hD huR hA hAD T hx hfactor))
  rw [integral_const_mul, integral_add hprod (hH.const_mul (2 * D)), integral_const_mul] at hi
  have hrep : (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ u x) =
      s • ∫ y : ℂ, anisotropicLaplacian T u y • anisotropicNewtonianKernel T (x - y) := by
    simpa only [s, anisotropicLaplacian, anisotropicNewtonianKernel, planarNewtonianGradientKernel] using
      gradient_eq_anisotropic_newtonian_integral hu huc T x
  calc ‖(InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ u x)‖ =
      s * ‖∫ y : ℂ, anisotropicLaplacian T u y • anisotropicNewtonianKernel T (x - y)‖ := by
        rw [hrep, norm_smul, Real.norm_of_nonneg hs]
       _ ≤ s * (M * ((∫ y : ℂ, truncatedInverseNorm R (x - y) * ‖coefficientLaplacian A u y‖) +
           2 * D * ∫ y : ℂ, ‖fderiv ℝ (fderiv ℝ u) y‖)) := mul_le_mul_of_nonneg_left hi hs
       _ ≤ _ := by
         rw [← mul_assoc]
         apply mul_le_mul_of_nonneg_left _ (mul_nonneg hs hM)
         exact add_le_add (source_profile_bound hq hF R x)
           (by simpa only [mul_assoc] using
             mul_le_mul_of_nonneg_left (hessian_L1_le_L2 hu huc huR) (mul_nonneg (by norm_num) hD))


/-- A uniform bound on the actual gradient using the literal coefficient-Hessian
operator in native `Lq`, for every real `q > 2`, and the actual Hessian in native
`L²`. The positive constant is chosen before both `A` and `u`, and no elliptic
estimate is a premise. -/
theorem exists_uniform_gradient_lp_bound_of_C1_coefficients (q : ℝ) (hq : 2 < q)
    (c L D R : ℝ)
    (hc : 0 < c) (hL : 0 < L) (hD : 0 ≤ D) (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : ℂ → ℂ →L[ℝ] ℂ), ContDiff ℝ 1 A →
      (∀ z ∈ Metric.closedBall (0 : ℂ) R, (A z).toLinearMap.IsSymmetric) →
      (∀ z ∈ Metric.closedBall (0 : ℂ) R, ∀ v : ℂ, c * ‖v‖ ^ 2 ≤ inner ℝ (A z v) v) →
      (∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖A z‖ ≤ L) →
      (∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖fderiv ℝ A z‖ ≤ D) →
      ∀ (u : ℂ → ℝ), ContDiff ℝ 2 u → HasCompactSupport u →
      tsupport u ⊆ Metric.closedBall (0 : ℂ) R → ∀ x ∈ Metric.closedBall (0 : ℂ) R,
      ‖(InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ u x)‖ ≤ C *
        ((eLpNorm (fun y : ℂ ↦
            fderiv ℝ (fderiv ℝ u) y (A y 1) 1 +
              fderiv ℝ (fderiv ℝ u) y (A y Complex.I) Complex.I)
            (ENNReal.ofReal q) (volume : Measure ℂ)).toReal +
          (eLpNorm (fun y : ℂ ↦ fderiv ℝ (fderiv ℝ u) y) 2 (volume : Measure ℂ)).toReal) := by
  let k : ℝ := (eLpNorm (truncatedInverseNorm R) (ENNReal.ofReal (q / (q - 1))) (volume : Measure ℂ)).toReal
  let w : ℝ := ballL2Weight R
  let b : ℝ := (2 * Real.pi * c)⁻¹ * ((Real.sqrt c)⁻¹ * Real.sqrt L)
  let C : ℝ := b * (k + 2 * D * w) + 1
  have hk : 0 ≤ k := ENNReal.toReal_nonneg
  have hw : 0 ≤ w := ENNReal.toReal_nonneg
  have hb : 0 < b := by dsimp only [b]; positivity
  have hC : 0 < C := by
    dsimp only [C]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hb.le (add_nonneg hk (by positivity))) zero_lt_one
  refine ⟨C, hC, ?_⟩
  intro A hA hsym hcoerce hbound hder u hu huc huR x hx
  obtain ⟨T, hfactor, hT, hTi, hdlo, _⟩ :=
    exists_positive_operator_factor (A x) (hsym x hx) hc (hcoerce x hx) (hbound x hx)
  have hdT : c ≤ |T.toContinuousLinearMap.det| := by
    change c ≤ |LinearMap.det T.toLinearMap|
    simpa only [Complex.finrank_real_complex, Real.sq_sqrt hc.le] using hdlo
  have hscale : (2 * Real.pi * |T.toContinuousLinearMap.det|)⁻¹ ≤ (2 * Real.pi * c)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity : 0 < 2 * Real.pi * c)
      (mul_le_mul_of_nonneg_left hdT (by positivity : 0 ≤ 2 * Real.pi))
  have hM : ‖T.symm.toContinuousLinearMap‖ * ‖T.toContinuousLinearMap‖ ≤
      (Real.sqrt c)⁻¹ * Real.sqrt L :=
    mul_le_mul hTi hT (norm_nonneg _) (by positivity)
  have hTb : (2 * Real.pi * |T.toContinuousLinearMap.det|)⁻¹ *
      (‖T.symm.toContinuousLinearMap‖ * ‖T.toContinuousLinearMap‖) ≤ b :=
    mul_le_mul hscale hM (by positivity) (by positivity)
  have hH : Continuous (fderiv ℝ (fderiv ℝ u)) :=
    (hu.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).continuous_fderiv (by norm_num)
  have hHeq : eLpNorm (fun y : ℂ ↦ ‖fderiv ℝ (fderiv ℝ u) y‖) 2 (volume : Measure ℂ) =
      eLpNorm (fun y : ℂ ↦ fderiv ℝ (fderiv ℝ u) y) 2 (volume : Measure ℂ) :=
    eLpNorm_norm (F := (ℂ →L[ℝ] ℂ →L[ℝ] ℝ)) _ hH.aestronglyMeasurable
  have hg := gradient_bound_of_factor hq hu huc hA hR hD huR hder T hx hfactor
  rw [hHeq] at hg
  let fN : ℝ := (eLpNorm (coefficientLaplacian A u) (ENNReal.ofReal q) (volume : Measure ℂ)).toReal
  let hN : ℝ := (eLpNorm (fun y : ℂ ↦ fderiv ℝ (fderiv ℝ u) y) 2 (volume : Measure ℂ)).toReal
  have hfN : 0 ≤ fN := ENNReal.toReal_nonneg
  have hhN : 0 ≤ hN := ENNReal.toReal_nonneg
  have hI : 0 ≤ k * fN + 2 * D * w * hN := by positivity
  change ‖(InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ u x)‖ ≤ C * (fN + hN)
  calc ‖(InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ u x)‖ ≤
      ((2 * Real.pi * |T.toContinuousLinearMap.det|)⁻¹ *
        (‖T.symm.toContinuousLinearMap‖ * ‖T.toContinuousLinearMap‖)) *
          (k * fN + 2 * D * w * hN) := hg
       _ ≤ b * (k * fN + 2 * D * w * hN) := mul_le_mul_of_nonneg_right hTb hI
       _ ≤ C * (fN + hN) := by
         have hcross : 0 ≤ k * hN + 2 * D * w * fN := by positivity
         have hcpos := mul_nonneg hb.le hcross
         dsimp only [C]
         nlinarith

end CriticalPoint
