module

public import CriticalPoint.Analysis.AnisotropicNewtonianGradient
public import CriticalPoint.Algebra.PositiveOperatorFactor
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Finiteness

/-!
# A genuine planar frozen-coefficient gradient estimate

For positive constants `c`, `L`, `R` and a nonnegative derivative bound `D`, a
single positive constant controls the actual Riesz gradient of every compactly
supported `C²` real function by the native `L³` norm of its actual nondivergence
operator and the native `L²` norm of its actual Hessian. The constant precedes
both the coefficient field and the function. The original `C¹` coefficient is
symmetric, `c`-coercive, and bounded by `L`, with actual derivative bounded by `D`
on the closed ball containing the support and the evaluation point. No factor,
Green representation, elliptic estimate or norm-finiteness assertion is supplied
as a hypothesis.

At each evaluation point, the genuine positive-operator theorem factors the
actual coefficient. The proved anisotropic Newtonian formula represents the
actual gradient. A bilinear trace identity replaces its frozen Hessian
contraction by the literal variable-coefficient operator plus a difference term.
The mean-value theorem gives an actual coefficient difference of order distance,
which cancels the Newtonian `1 / distance` singularity. The remainder is bounded
by Hessian `L¹`, then by finite-volume Cauchy--Schwarz and Hessian `L²`. For the
source, the literal truncated `1 / distance` kernel belongs to `L^{3/2}` by the
planar singular-power integrability theorem, so genuine Hölder `3 × 3/2` applies.
Continuity and compact support derive the required source and Hessian norm
finiteness. The factor's norm and determinant estimates make the constant uniform.

This supplies the compact smooth scalar estimate for the `L³`-source divergence
bound needed in the duality part of Proposition 3.6 of the source paper, after
the rough tensor resolvent equation. The passage from the actual tensor PDE,
cutoffs and its `H²` bound, and the final localized `L¹`-remainder duality are
separate consumers; they are not assumed or asserted here.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace ContDiff
noncomputable section
namespace CriticalPoint

/-- The literal nondivergence operator obtained by contracting the actual Hessian
with the actual coefficient in the real orthonormal basis `1, I`. -/
def coefficientLaplacian (A : ℂ → ℂ →L[ℝ] ℂ) (u : ℂ → ℝ) (y : ℂ) : ℝ :=
  fderiv ℝ (fderiv ℝ u) y (A y 1) 1 +
    fderiv ℝ (fderiv ℝ u) y (A y Complex.I) Complex.I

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

private lemma truncatedInverseNorm_memLp (R : ℝ) : MemLp (truncatedInverseNorm R) (3 / 2) (volume : Measure ℂ) := by
  have hm : AEStronglyMeasurable (truncatedInverseNorm R) (volume : Measure ℂ) := by
    exact (measurable_norm.inv.indicator Metric.isOpen_ball.measurableSet).aestronglyMeasurable
  apply (integrable_norm_rpow_iff hm (by norm_num) (by finiteness)).mp
  have hi : IntegrableOn (fun z : ℂ ↦ (‖z‖⁻¹) ^ (3 / 2 : ℝ)) (Metric.ball 0 (3 * R)) := by
    apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := 3 / 2) (by norm_num) (by norm_num)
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
  · simp [truncatedInverseNorm, hz]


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

private lemma coefficientLaplacian_memLp {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u)
    (huc : HasCompactSupport u) {A : ℂ → ℂ →L[ℝ] ℂ} (hA : Continuous A) :
    MemLp (coefficientLaplacian A u) 3 (volume : Measure ℂ) := by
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

private lemma shifted_profile_memLp (R : ℝ) (x : ℂ) :
    MemLp (fun y : ℂ ↦ truncatedInverseNorm R (x - y)) (3 / 2) (volume : Measure ℂ) :=
  (truncatedInverseNorm_memLp R).comp_measurePreserving (volume.measurePreserving_sub_left x)

private lemma source_profile_bound {F : ℂ → ℝ} (hF : MemLp F 3 (volume : Measure ℂ)) (R : ℝ) (x : ℂ) :
    (∫ y : ℂ, truncatedInverseNorm R (x - y) * ‖F y‖) ≤
      (eLpNorm (truncatedInverseNorm R) (3 / 2) (volume : Measure ℂ)).toReal *
        (eLpNorm F 3 (volume : Measure ℂ)).toReal := by
  have hh := integral_norm_mul_le_nativeLp
    (by norm_num [Real.holderConjugate_iff] : (3 / 2 : ℝ).HolderConjugate 3)
    (by simpa only [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
      using shifted_profile_memLp R x) (by simpa using hF)
  have he : eLpNorm (fun y : ℂ ↦ truncatedInverseNorm R (x - y)) (3 / 2) (volume : Measure ℂ) =
      eLpNorm (truncatedInverseNorm R) (3 / 2) (volume : Measure ℂ) :=
    eLpNorm_comp_measurePreserving (truncatedInverseNorm_memLp R).aestronglyMeasurable
      (volume.measurePreserving_sub_left x)
  simp only [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat,
    Real.norm_of_nonneg (truncatedInverseNorm_nonneg R _), he] at hh
  exact hh


local instance holder_three_three_halves : ENNReal.HolderTriple 3 (3 / 2) 1 where
  inv_add_inv_eq_inv := by
    have h32 : (3 / 2 : ENNReal) ≠ 0 := by simp
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num [ENNReal.toReal_inv, ENNReal.toReal_div]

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


private lemma gradient_bound_of_factor {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u) (huc : HasCompactSupport u)
    {A : ℂ → ℂ →L[ℝ] ℂ} (hA : ContDiff ℝ 1 A) {R D : ℝ} (hR : 0 < R) (hD : 0 ≤ D)
    (huR : tsupport u ⊆ Metric.closedBall (0 : ℂ) R)
    (hAD : ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖fderiv ℝ A z‖ ≤ D)
    (T : ℂ ≃L[ℝ] ℂ) {x : ℂ} (hx : x ∈ Metric.closedBall (0 : ℂ) R)
    (hfactor : A x = T.toContinuousLinearMap.comp T.toContinuousLinearMap.adjoint) :
    ‖(InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ u x)‖ ≤
      ((2 * Real.pi * |T.toContinuousLinearMap.det|)⁻¹ *
        (‖T.symm.toContinuousLinearMap‖ * ‖T.toContinuousLinearMap‖)) *
      ((eLpNorm (truncatedInverseNorm R) (3 / 2) (volume : Measure ℂ)).toReal *
          (eLpNorm (coefficientLaplacian A u) 3 (volume : Measure ℂ)).toReal +
        2 * D * ballL2Weight R *
          (eLpNorm (fun y : ℂ ↦ ‖fderiv ℝ (fderiv ℝ u) y‖) 2 (volume : Measure ℂ)).toReal) := by
  let M : ℝ := ‖T.symm.toContinuousLinearMap‖ * ‖T.toContinuousLinearMap‖
  let s : ℝ := (2 * Real.pi * |T.toContinuousLinearMap.det|)⁻¹
  have hM : 0 ≤ M := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hs : 0 ≤ s := by dsimp only [s]; positivity
  have hF := coefficientLaplacian_memLp hu huc hA.continuous
  have hprod : Integrable (fun y : ℂ ↦ truncatedInverseNorm R (x - y) * ‖coefficientLaplacian A u y‖) :=
    (shifted_profile_memLp R x).integrable_mul hF.norm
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
         exact add_le_add (source_profile_bound hF R x)
           (by simpa only [mul_assoc] using
             mul_le_mul_of_nonneg_left (hessian_L1_le_L2 hu huc huR) (mul_nonneg (by norm_num) hD))


/- The positive factor is obtained at the evaluation point, not supplied. Its
quantitative norm and determinant bounds remove all dependence on the chosen
factor and yield a constant preceding both the coefficient and the function. -/
private lemma exists_uniform_gradient_bound_aux (c L D R : ℝ)
    (hc : 0 < c) (hL : 0 < L) (hD : 0 ≤ D) (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : ℂ → ℂ →L[ℝ] ℂ), ContDiff ℝ 1 A →
      (∀ z ∈ Metric.closedBall (0 : ℂ) R, (A z).toLinearMap.IsSymmetric) →
      (∀ z ∈ Metric.closedBall (0 : ℂ) R, ∀ v : ℂ, c * ‖v‖ ^ 2 ≤ inner ℝ (A z v) v) →
      (∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖A z‖ ≤ L) →
      (∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖fderiv ℝ A z‖ ≤ D) →
      ∀ (u : ℂ → ℝ), ContDiff ℝ 2 u → HasCompactSupport u →
      tsupport u ⊆ Metric.closedBall (0 : ℂ) R → ∀ x ∈ Metric.closedBall (0 : ℂ) R,
      ‖(InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ u x)‖ ≤ C *
        ((eLpNorm (coefficientLaplacian A u) 3 (volume : Measure ℂ)).toReal +
          (eLpNorm (fun y : ℂ ↦ fderiv ℝ (fderiv ℝ u) y) 2 (volume : Measure ℂ)).toReal) := by
  let k : ℝ := (eLpNorm (truncatedInverseNorm R) (3 / 2) (volume : Measure ℂ)).toReal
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
  have hg := gradient_bound_of_factor hu huc hA hR hD huR hder T hx hfactor
  rw [hHeq] at hg
  let fN : ℝ := (eLpNorm (coefficientLaplacian A u) 3 (volume : Measure ℂ)).toReal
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

/-- A uniform bound on the actual gradient using the literal coefficient-Hessian
operator in native `L³` and the actual Hessian in native `L²`. The positive constant
is chosen before both `A` and `u`, and no elliptic estimate is a premise. -/
theorem exists_uniform_gradient_bound_of_C1_coefficients (c L D R : ℝ)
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
            3 (volume : Measure ℂ)).toReal +
          (eLpNorm (fun y : ℂ ↦ fderiv ℝ (fderiv ℝ u) y) 2 (volume : Measure ℂ)).toReal) := by
  have h := exists_uniform_gradient_bound_aux c L D R hc hL hD hR
  unfold coefficientLaplacian at h
  exact h

end CriticalPoint
