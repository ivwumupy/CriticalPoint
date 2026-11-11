module

public import CriticalPoint.Analysis.FrozenCoefficientGradientLp
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Frozen gradient estimates on native Hilbert planes for every q > 2

On any real Hilbert space of dimension two, the actual gradient of a compactly
supported smooth scalar is bounded, for every real `q > 2`, by the native `Lq`
norm of the literal coefficient–Hessian contraction and the native `L²` norm of
the derivative of its gradient. A single positive constant depends on `q` and
the coercivity, coefficient, derivative and radius bounds, and precedes the
center, coefficient and scalar. The coefficient is `C¹` and need not be symmetric.

Translate the center to zero and use a real linear isometry to the complex
plane. The chain rule transports the actual gradient and its derivative;
conjugation preserves operator norms. Isometries and translations preserve the
original volume, giving exact native `Lp` norm identities. Average the transported
coefficient with its adjoint. This preserves coercivity and the given bounds,
including the actual derivative bound. Symmetry of the actual second Fréchet
derivative removes the skew-adjoint part from the contraction, and cyclicity
and invariance of trace identify the result with the literal sum in the original
standard orthonormal basis. The general-q complex frozen-coefficient estimate
then applies.

This is the compact smooth local elliptic input for every `p′ > 2` in Gu–Yau,
`critical-points.pdf`, Theorem 3.6, p. 11. The cutoff consumer uses this estimate
with a globally extended coefficient and a localized scalar; localization and
the broader Riemannian tensor assembly are separate steps.
-/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ContDiff Topology
namespace CriticalPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def operatorTransport (J : E ≃ₗᵢ[ℝ] ℂ) :
    (E →L[ℝ] E) →L[ℝ] (ℂ →L[ℝ] ℂ) :=
  (J.toContinuousLinearEquiv.arrowCongr J.toContinuousLinearEquiv).toContinuousLinearMap

private lemma operatorTransport_apply (J : E ≃ₗᵢ[ℝ] ℂ) (T : E →L[ℝ] E) (z : ℂ) :
    operatorTransport J T z = J (T (J.symm z)) := rfl

private lemma operatorTransport_norm (J : E ≃ₗᵢ[ℝ] ℂ) (T : E →L[ℝ] E) :
    ‖operatorTransport J T‖ = ‖T‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro z
    simpa only [operatorTransport_apply, J.norm_map, J.symm.norm_map] using
      T.le_opNorm (J.symm z)
  · apply T.opNorm_le_bound (norm_nonneg _)
    intro x
    simpa only [operatorTransport_apply, J.norm_map, J.symm_apply_apply] using
      (operatorTransport J T).le_opNorm (J x)

private def symmetrize : (ℂ →L[ℝ] ℂ) →L[ℝ] (ℂ →L[ℝ] ℂ) :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ _ +
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap)

private lemma symmetrize_apply (T : ℂ →L[ℝ] ℂ) :
    symmetrize T = (1 / 2 : ℝ) • (T + T.adjoint) := rfl

private lemma symmetrize_norm (T : ℂ →L[ℝ] ℂ) : ‖symmetrize T‖ ≤ ‖T‖ := by
  rw [symmetrize_apply, norm_smul]
  calc
    _ ≤ |(1 / 2 : ℝ)| * (‖T‖ + ‖T.adjoint‖) := by
      rw [Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg _)
    _ = ‖T‖ := by rw [LinearIsometryEquiv.norm_map]; norm_num; ring

private lemma symmetrize_inner (T : ℂ →L[ℝ] ℂ) (v : ℂ) :
    inner ℝ (symmetrize T v) v = inner ℝ (T v) v := by
  simp only [symmetrize_apply, smul_apply,
    add_apply, real_inner_smul_left, inner_add_left,
    ContinuousLinearMap.adjoint_inner_left]
  rw [real_inner_comm v (T v)]
  ring

private lemma symmetrize_symmetric (T : ℂ →L[ℝ] ℂ) :
    (symmetrize T).toLinearMap.IsSymmetric := by
  intro v w
  simp only [symmetrize_apply, ContinuousLinearMap.coe_coe,
    smul_apply, add_apply,
    real_inner_smul_left, inner_add_left, real_inner_smul_right, inner_add_right,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  ring

variable [FiniteDimensional ℝ E]

private lemma gradient_smooth {u : E → ℝ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (_root_.gradient u) :=
  (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (hu.fderiv_right (by simp))

private lemma gradient_derivative {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (y v w : E) :
    inner ℝ (fderiv ℝ (_root_.gradient u) y v) w =
      fderiv ℝ (fderiv ℝ u) y v w := by
  have h := ((InnerProductSpace.toDual ℝ E).symm.hasFDerivAt.comp y
    ((hu.fderiv_right (m := ∞) (by simp)).differentiable (by simp) y).hasFDerivAt).fderiv
  change inner ℝ (fderiv ℝ ((InnerProductSpace.toDual ℝ E).symm ∘ fderiv ℝ u) y v) w = _
  rw [h]
  exact InnerProductSpace.toDual_symm_apply

private lemma gradient_derivative_norm {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (y : E) :
    ‖fderiv ℝ (_root_.gradient u) y‖ = ‖fderiv ℝ (fderiv ℝ u) y‖ := by
  have h := ((InnerProductSpace.toDual ℝ E).symm.hasFDerivAt.comp y
    ((hu.fderiv_right (m := ∞) (by simp)).differentiable (by simp) y).hasFDerivAt).fderiv
  change ‖fderiv ℝ ((InnerProductSpace.toDual ℝ E).symm ∘ fderiv ℝ u) y‖ = _
  rw [h]
  exact ContinuousLinearMap.opNorm_linearIsometryEquiv_comp _ _

private lemma gradient_affine (J : E ≃ₗᵢ[ℝ] ℂ) (a : E)
    {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (z : ℂ) :
    _root_.gradient (fun w ↦ u (J.symm w + a)) z =
      J (_root_.gradient u (J.symm z + a)) := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left]
  have hd := ((hu.differentiable (by simp) (J.symm z + a)).hasFDerivAt.comp z
    (J.symm.hasFDerivAt.add_const a)).fderiv
  change fderiv ℝ (fun w ↦ u (J.symm w + a)) z = _ at hd
  rw [hd]
  change fderiv ℝ u (J.symm z + a) (J.symm v) = _
  rw [← inner_gradient_left, ← J.inner_map_map]
  simp

private lemma gradient_derivative_affine (J : E ≃ₗᵢ[ℝ] ℂ) (a : E)
    {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (z : ℂ) :
    fderiv ℝ (_root_.gradient (fun w ↦ u (J.symm w + a))) z =
      operatorTransport J (fderiv ℝ (_root_.gradient u) (J.symm z + a)) := by
  have he : _root_.gradient (fun w ↦ u (J.symm w + a)) =
      fun w ↦ J (_root_.gradient u (J.symm w + a)) := funext (gradient_affine J a hu)
  rw [he]
  exact (J.hasFDerivAt.comp z
    (((gradient_smooth hu).differentiable (by simp) _).hasFDerivAt.comp z
      (J.symm.hasFDerivAt.add_const a))).fderiv

private lemma coefficient_trace {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u)
    (B : ℂ → ℂ →L[ℝ] ℂ) (z : ℂ) :
    coefficientLaplacian B u z = LinearMap.trace ℝ ℂ
      ((B z).toLinearMap.comp (fderiv ℝ (_root_.gradient u) z).toLinearMap) := by
  rw [LinearMap.trace_comp_comm',
    LinearMap.trace_eq_sum_inner _ Complex.orthonormalBasisOneI]
  simp only [Fin.sum_univ_two, Complex.coe_orthonormalBasisOneI,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
  rw [real_inner_comm _ (1 : ℂ), real_inner_comm _ Complex.I,
    gradient_derivative hu, gradient_derivative hu]
  rfl

private lemma coefficient_affine (J : E ≃ₗᵢ[ℝ] ℂ) (a : E)
    {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (A : E → E →L[ℝ] E) (z : ℂ) :
    coefficientLaplacian (fun w ↦ operatorTransport J (A (J.symm w + a)))
      (fun w ↦ u (J.symm w + a)) z =
      ∑ i, inner ℝ
        (A (J.symm z + a) (fderiv ℝ (_root_.gradient u) (J.symm z + a)
          (stdOrthonormalBasis ℝ E i))) (stdOrthonormalBasis ℝ E i) := by
  have hw : ContDiff ℝ ∞ (fun w ↦ u (J.symm w + a)) :=
    hu.comp (J.symm.contDiff.add contDiff_const)
  rw [coefficient_trace hw,
    gradient_derivative_affine J a hu]
  have he : (operatorTransport J (A (J.symm z + a))).toLinearMap.comp
        (operatorTransport J (fderiv ℝ (_root_.gradient u) (J.symm z + a))).toLinearMap =
      J.toLinearEquiv.conj ((A (J.symm z + a)).toLinearMap.comp
        (fderiv ℝ (_root_.gradient u) (J.symm z + a)).toLinearMap) := by
    ext v
    simp [operatorTransport_apply, LinearEquiv.conj_apply]
  rw [he, LinearMap.trace_conj', LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ E)]
  apply Finset.sum_congr rfl
  intro i _
  exact real_inner_comm _ _

private lemma complex_coordinates (z : ℂ) :
    z = z.re • (1 : ℂ) + z.im • Complex.I := by
  simpa only [Complex.real_smul, mul_one] using (Complex.re_add_im z).symm

private lemma adjoint_one (T : ℂ →L[ℝ] ℂ) :
    T.adjoint 1 = (T 1).re • (1 : ℂ) + (T Complex.I).re • Complex.I := by
  have h₁ := T.adjoint_inner_left 1 1
  have hI := T.adjoint_inner_left Complex.I 1
  have hone (z : ℂ) : inner ℝ z (1 : ℂ) = z.re := by
    simp [real_inner_eq_re_inner, RCLike.inner_apply]
  have hIm (z : ℂ) : inner ℝ z Complex.I = z.im := by
    simp [real_inner_eq_re_inner, RCLike.inner_apply]
  rw [hone, real_inner_comm _ 1, hone] at h₁
  rw [hIm, real_inner_comm _ 1, hone] at hI
  rw [complex_coordinates (T.adjoint 1), h₁, hI]

private lemma adjoint_I (T : ℂ →L[ℝ] ℂ) :
    T.adjoint Complex.I = (T 1).im • (1 : ℂ) + (T Complex.I).im • Complex.I := by
  have h₁ := T.adjoint_inner_left 1 Complex.I
  have hI := T.adjoint_inner_left Complex.I Complex.I
  have hone (z : ℂ) : inner ℝ z (1 : ℂ) = z.re := by
    simp [real_inner_eq_re_inner, RCLike.inner_apply]
  have hIm (z : ℂ) : inner ℝ z Complex.I = z.im := by
    simp [real_inner_eq_re_inner, RCLike.inner_apply]
  rw [hone, real_inner_comm _ Complex.I, hIm] at h₁
  rw [hIm, real_inner_comm _ Complex.I, hIm] at hI
  rw [complex_coordinates (T.adjoint Complex.I), h₁, hI]

private lemma coefficient_symmetrize {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u)
    (B : ℂ → ℂ →L[ℝ] ℂ) (z : ℂ) :
    coefficientLaplacian (fun w ↦ symmetrize (B w)) u z = coefficientLaplacian B u z := by
  let H := fderiv ℝ (fderiv ℝ u) z
  have hs : H 1 Complex.I = H Complex.I 1 :=
    (hu.contDiffAt.isSymmSndFDerivAt (by simp)).eq 1 Complex.I
  have hAdj : H ((B z).adjoint 1) 1 + H ((B z).adjoint Complex.I) Complex.I =
      H (B z 1) 1 + H (B z Complex.I) Complex.I := by
    rw [adjoint_one, adjoint_I]
    nth_rw 3 [complex_coordinates (B z 1)]
    nth_rw 3 [complex_coordinates (B z Complex.I)]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    rw [hs]
    ring
  change H (symmetrize (B z) 1) 1 + H (symmetrize (B z) Complex.I) Complex.I = _
  simp only [symmetrize_apply, smul_apply, add_apply, map_add, map_smul, smul_eq_mul]
  change _ = H (B z 1) 1 + H (B z Complex.I) Complex.I
  linarith

omit [FiniteDimensional ℝ E] in
private lemma transformed_coefficient_derivative_bound (J : E ≃ₗᵢ[ℝ] ℂ) (a : E)
    {A : E → E →L[ℝ] E} (hA : ContDiff ℝ 1 A) (z : ℂ) :
    ‖fderiv ℝ (fun w ↦ symmetrize (operatorTransport J (A (J.symm w + a)))) z‖ ≤
      ‖fderiv ℝ A (J.symm z + a)‖ := by
  have hd := (symmetrize.hasFDerivAt.comp z ((operatorTransport J).hasFDerivAt.comp z
    (((hA.differentiable (by norm_num)) _).hasFDerivAt.comp z
      (J.symm.hasFDerivAt.add_const a)))).fderiv
  change fderiv ℝ (fun w ↦ symmetrize (operatorTransport J (A (J.symm w + a)))) z = _ at hd
  rw [hd]
  apply ContinuousLinearMap.opNorm_le_bound (𝕜 := ℝ) _ (ContinuousLinearMap.opNorm_nonneg _)
  intro v
  change ‖symmetrize (operatorTransport J (fderiv ℝ A (J.symm z + a) (J.symm v)))‖ ≤ _
  calc
    _ ≤ ‖operatorTransport J (fderiv ℝ A (J.symm z + a) (J.symm v))‖ := symmetrize_norm _
    _ = ‖fderiv ℝ A (J.symm z + a) (J.symm v)‖ := operatorTransport_norm _ _
    _ ≤ ‖fderiv ℝ A (J.symm z + a)‖ * ‖v‖ := by
      simpa only [J.symm.norm_map] using (fderiv ℝ A (J.symm z + a)).le_opNorm (J.symm v)

variable [MeasurableSpace E] [BorelSpace E]

private lemma affine_measurePreserving (J : E ≃ₗᵢ[ℝ] ℂ) (a : E) :
    MeasurePreserving (fun z ↦ J.symm z + a) volume volume :=
  (measurePreserving_add_right volume a).comp J.symm.measurePreserving

private lemma hessian_eLpNorm_affine (J : E ≃ₗᵢ[ℝ] ℂ) (a : E)
    {u : E → ℝ} (hu : ContDiff ℝ ∞ u) :
    eLpNorm (fderiv ℝ (fderiv ℝ (fun z ↦ u (J.symm z + a)))) 2 volume =
      eLpNorm (fderiv ℝ (_root_.gradient u)) 2 volume := by
  have hw : ContDiff ℝ ∞ (fun z ↦ u (J.symm z + a)) :=
    hu.comp (J.symm.contDiff.add contDiff_const)
  have hH : Continuous (fderiv ℝ (fderiv ℝ (fun z ↦ u (J.symm z + a)))) :=
    (hw.fderiv_right (m := ∞) (by simp)).continuous_fderiv (by simp)
  have hG : Continuous (fderiv ℝ (_root_.gradient u)) :=
    (gradient_smooth hu).continuous_fderiv (by simp)
  calc
    _ = eLpNorm (fun z ↦ fderiv ℝ (_root_.gradient u) (J.symm z + a)) 2 volume := by
      have hG' : Continuous (fun z : ℂ ↦ fderiv ℝ (_root_.gradient u) (J.symm z + a)) :=
        hG.comp (J.symm.continuous.add continuous_const)
      apply eLpNorm_congr_norm_ae (F := ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (G := E →L[ℝ] E)
        hH.aestronglyMeasurable hG'.aestronglyMeasurable
      filter_upwards [] with z
      rw [← gradient_derivative_norm hw z, gradient_derivative_affine J a hu,
        operatorTransport_norm]
    _ = _ := eLpNorm_comp_measurePreserving hG.aestronglyMeasurable (affine_measurePreserving J a)

/-- The frozen planar gradient estimate in the original Hilbert and volume
instances, for every real `q > 2`, with arbitrary center and without coefficient
symmetry. The positive constant precedes the center, coefficient and scalar. -/
theorem exists_uniform_native_gradient_lp_bound (q : ℝ) (hq : 2 < q)
    (hdim : Module.finrank ℝ E = 2) (c L D R : ℝ)
    (hc : 0 < c) (hL : 0 < L) (hD : 0 ≤ D) (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : E) (A : E → E →L[ℝ] E), ContDiff ℝ 1 A →
      (∀ z ∈ Metric.closedBall a R, ∀ v : E, c * ‖v‖ ^ 2 ≤ inner ℝ (A z v) v) →
      (∀ z ∈ Metric.closedBall a R, ‖A z‖ ≤ L) →
      (∀ z ∈ Metric.closedBall a R, ‖fderiv ℝ A z‖ ≤ D) →
      ∀ (u : E → ℝ), ContDiff ℝ ∞ u → HasCompactSupport u →
      tsupport u ⊆ Metric.closedBall a R → ∀ x ∈ Metric.closedBall a R,
      ‖_root_.gradient u x‖ ≤ C *
        ((eLpNorm (fun y ↦ ∑ i, inner ℝ
          (A y (fderiv ℝ (_root_.gradient u) y (stdOrthonormalBasis ℝ E i)))
          (stdOrthonormalBasis ℝ E i)) (ENNReal.ofReal q) volume).toReal +
          (eLpNorm (fderiv ℝ (_root_.gradient u)) 2 volume).toReal) := by
  classical
  obtain ⟨C, hC, hbound⟩ :=
    exists_uniform_gradient_lp_bound_of_C1_coefficients q hq c L D R hc hL hD hR
  refine ⟨C, hC, ?_⟩
  intro a A hA hAc hAL hAD u hu huc huR x hx
  let J : E ≃ₗᵢ[ℝ] ℂ :=
    (stdOrthonormalBasis ℝ E).equiv Complex.orthonormalBasisOneI (finCongr hdim)
  let B : ℂ → ℂ →L[ℝ] ℂ := fun z ↦ symmetrize (operatorTransport J (A (J.symm z + a)))
  let w : ℂ → ℝ := fun z ↦ u (J.symm z + a)
  let z : ℂ := J (x - a)
  have hball (v : ℂ) (hv : v ∈ Metric.closedBall (0 : ℂ) R) :
      J.symm v + a ∈ Metric.closedBall a R := by
    simpa only [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_right,
      J.symm.norm_map, sub_zero] using hv
  have hB : ContDiff ℝ 1 B :=
    symmetrize.contDiff.comp ((operatorTransport J).contDiff.comp
      (hA.comp (J.symm.contDiff.add contDiff_const)))
  have hBs (v : ℂ) (_hv : v ∈ Metric.closedBall (0 : ℂ) R) :
      (B v).toLinearMap.IsSymmetric := symmetrize_symmetric _
  have hBc (v : ℂ) (hv : v ∈ Metric.closedBall (0 : ℂ) R) (q : ℂ) :
      c * ‖q‖ ^ 2 ≤ inner ℝ (B v q) q := by
    dsimp only [B]
    rw [symmetrize_inner, operatorTransport_apply, ← J.symm.inner_map_map, J.symm_apply_apply]
    simpa only [J.symm.norm_map] using
      hAc (J.symm v + a) (hball v hv) (J.symm q)
  have hBL (v : ℂ) (hv : v ∈ Metric.closedBall (0 : ℂ) R) : ‖B v‖ ≤ L := by
    exact (symmetrize_norm _).trans ((operatorTransport_norm J _).le.trans
      (hAL _ (hball v hv)))
  have hBD (v : ℂ) (hv : v ∈ Metric.closedBall (0 : ℂ) R) : ‖fderiv ℝ B v‖ ≤ D :=
    (transformed_coefficient_derivative_bound J a hA v).trans (hAD _ (hball v hv))
  have hw : ContDiff ℝ ∞ w := hu.comp (J.symm.contDiff.add contDiff_const)
  let F : ℂ ≃ₜ E := J.symm.toHomeomorph.trans (Homeomorph.addRight a)
  have hwc : HasCompactSupport w := huc.comp_homeomorph F
  have hwR : tsupport w ⊆ Metric.closedBall (0 : ℂ) R := by
    change tsupport (u ∘ F) ⊆ _
    rw [tsupport_comp_eq_preimage]
    intro v hv
    have h := huR hv
    change J.symm v + a ∈ Metric.closedBall a R at h
    simpa only [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_right,
      J.symm.norm_map, sub_zero] using h
  have hz : z ∈ Metric.closedBall (0 : ℂ) R := by
    simpa only [z, Metric.mem_closedBall, dist_eq_norm, sub_zero, J.norm_map] using hx
  have hh := hbound B hB hBs hBc hBL hBD w (hw.of_le (by simp)) hwc hwR z hz
  let f : E → ℝ := fun y ↦ ∑ i, inner ℝ
    (A y (fderiv ℝ (_root_.gradient u) y (stdOrthonormalBasis ℝ E i)))
    (stdOrthonormalBasis ℝ E i)
  have hf : Continuous f := by
    have hH : Continuous (fderiv ℝ (_root_.gradient u)) :=
      (gradient_smooth hu).continuous_fderiv (by simp)
    dsimp only [f]
    fun_prop
  have hsource : coefficientLaplacian B w = fun v ↦ f (J.symm v + a) := by
    funext v
    rw [coefficient_symmetrize hw (fun v ↦ operatorTransport J (A (J.symm v + a))),
      coefficient_affine J a hu A v]
  have hsourceLp : eLpNorm (coefficientLaplacian B w) (ENNReal.ofReal q) volume =
      eLpNorm f (ENNReal.ofReal q) volume := by
    rw [hsource]
    exact eLpNorm_comp_measurePreserving hf.aestronglyMeasurable (affine_measurePreserving J a)
  have hHessianLp : eLpNorm (fderiv ℝ (fderiv ℝ w)) 2 volume =
      eLpNorm (fderiv ℝ (_root_.gradient u)) 2 volume := hessian_eLpNorm_affine J a hu
  have hgradient : ‖(InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ w z)‖ =
      ‖_root_.gradient u x‖ := by
    change ‖_root_.gradient (fun v ↦ u (J.symm v + a)) z‖ = _
    rw [gradient_affine J a hu, J.norm_map]
    simp only [z, J.symm_apply_apply, sub_add_cancel]
  change ‖(InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ w z)‖ ≤ C *
    ((eLpNorm (coefficientLaplacian B w) (ENNReal.ofReal q) volume).toReal +
      (eLpNorm (fderiv ℝ (fderiv ℝ w)) 2 volume).toReal) at hh
  rw [hgradient, hsourceLp, hHessianLp] at hh
  exact hh

end CriticalPoint
