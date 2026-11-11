module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Tactic

/-!
# Weak gradient transport through a smooth planar chart

An actual open partial homeomorphism of the complex plane, smooth on its true
source with smooth inverse on its true target, transports a locally tested
weak gradient pair for the native real plane. The original scalar and gradient
are integrable on the source. For each target compact smooth scalar test and
each real constant direction, the two literal transported pairings are
integrable on the target and obey the genuine weak integration-by-parts
identity. The transformed gradient pairing uses the derivative of the actual
inverse chart in the test direction. No whole-target higher-integrability,
regularity of the weak data, or chain-rule premise is required.

For a target direction `a`, use the smooth source vector field
`B(x) = |det D e(x)| • D e.symm(e x) a`. Inverse derivative identities follow
from the actual partial inverse laws. They make the determinant nonzero and
its absolute value smooth. Compact target tests pull back to genuine compact
source tests by zero extension, with support in the inverse image of their
closed support. Conversely, the derivative of a compact source test along `B`
transports by the native Jacobian formula to a compact target derivative, whose
integral is zero. Applying the product rule to compact vector tests gives
zero distributional divergence of `B`; actual local compact-test separation
gives almost-everywhere cancellation on the source.

The two real components of the compact vector test `(ψ ∘ e) • B` can therefore
be used in the original scalar weak identity. Its product rule, the actual
inverse derivative, and the genuine Bochner change of variables give both
integrability claims and the signed target identity. All steps use native
real derivatives and native planar volume. This is the local Sobolev chart
change needed to transport the scalar and projection-entry data to isothermal
coordinates in the Gu--Yau `critical-points.pdf` Proposition 4.4 route. No
metric, tensor, energy, or global Sobolev construction is asserted here.
-/

public section

open MeasureTheory Set Filter
open scoped Topology ContDiff
noncomputable section
namespace CriticalPoint

private def openExtend {F : Type*} [Zero F] (U : Set ℂ) (f : ℂ → F) : ℂ → F := U.indicator f

private theorem openExtend_regular {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U K : Set ℂ) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (f : ℂ → F) (hf : ContDiffOn ℝ ∞ f U) (hz : ∀ x ∈ U, x ∉ K → f x = 0) :
    ContDiff ℝ ∞ (openExtend U f) ∧ HasCompactSupport (openExtend U f) ∧
      tsupport (openExtend U f) ⊆ K := by
  have hzero (x : ℂ) (hx : x ∉ K) : openExtend U f x = 0 := by
    by_cases hxu : x ∈ U
    · rw [openExtend, indicator_of_mem hxu, hz x hxu hx]
    · exact indicator_of_notMem hxu f
  have hs : tsupport (openExtend U f) ⊆ K :=
    closure_minimal (Function.support_subset_iff'.mpr hzero) hK.isClosed
  refine ⟨contDiff_iff_contDiffAt.mpr (fun x ↦ ?_), hK.of_isClosed_subset (isClosed_tsupport _) hs, hs⟩
  by_cases hx : x ∈ K
  · have heq : openExtend U f =ᶠ[𝓝 x] f := by
      filter_upwards [hU.mem_nhds (hKU hx)] with y hy
      exact indicator_of_mem hy f
    exact (hf.contDiffAt (hU.mem_nhds (hKU hx))).congr_of_eventuallyEq heq
  · have heq : openExtend U f =ᶠ[𝓝 x] fun _ ↦ (0 : F) := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
      exact hzero y hy
    exact contDiffAt_const.congr_of_eventuallyEq heq

private theorem pullback_test_regular (e : OpenPartialHomeomorph ℂ ℂ)
    (he : ContDiffOn ℝ ∞ e e.source)
    (ψ : TestFunction ⟨e.target, e.open_target⟩ ℝ ⊤) :
    ContDiff ℝ ∞ (openExtend e.source (fun x ↦ ψ (e x))) ∧
      HasCompactSupport (openExtend e.source (fun x ↦ ψ (e x))) ∧
      tsupport (openExtend e.source (fun x ↦ ψ (e x))) ⊆ e.source := by
  let K : Set ℂ := e.symm '' tsupport (ψ : ℂ → ℝ)
  have hK : IsCompact K := ψ.hasCompactSupport.image_of_continuousOn
    (e.continuousOn_symm.mono ψ.tsupport_subset)
  have hKU : K ⊆ e.source := by
    rintro x ⟨y, hy, rfl⟩
    exact e.map_target (ψ.tsupport_subset hy)
  have hf : ContDiffOn ℝ ∞ (fun x ↦ ψ (e x)) e.source := ψ.contDiff.comp_contDiffOn he
  have hz (x : ℂ) (hx : x ∈ e.source) (hxK : x ∉ K) : ψ (e x) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    exact hxK ⟨e x, hmem, e.left_inv hx⟩
  obtain ⟨h1,h2,h3⟩ := openExtend_regular e.source K e.open_source hK hKU _ hf hz
  exact ⟨h1,h2,h3.trans hKU⟩

private def pullbackTest (e : OpenPartialHomeomorph ℂ ℂ)
    (he : ContDiffOn ℝ ∞ e e.source)
    (ψ : TestFunction ⟨e.target, e.open_target⟩ ℝ ⊤) :
    TestFunction ⟨e.source, e.open_source⟩ ℝ ⊤ :=
  ⟨openExtend e.source (fun x ↦ ψ (e x)), (pullback_test_regular e he ψ).1,
    (pullback_test_regular e he ψ).2.1, (pullback_test_regular e he ψ).2.2⟩

private theorem pullbackTest_eq (e : OpenPartialHomeomorph ℂ ℂ)
    (he : ContDiffOn ℝ ∞ e e.source)
    (ψ : TestFunction ⟨e.target, e.open_target⟩ ℝ ⊤) {x : ℂ} (hx : x ∈ e.source) :
    pullbackTest e he ψ x = ψ (e x) := by
  change e.source.indicator (fun y ↦ ψ (e y)) x = _
  exact indicator_of_mem hx _

private theorem derivative_inverse_left (e : OpenPartialHomeomorph ℂ ℂ)
    (he : ContDiffOn ℝ ∞ e e.source) (hes : ContDiffOn ℝ ∞ e.symm e.target)
    {x : ℂ} (hx : x ∈ e.source) :
    (fderiv ℝ e.symm (e x)).comp (fderiv ℝ e x) = ContinuousLinearMap.id ℝ ℂ := by
  have hD := ((hes.contDiffAt (e.open_target.mem_nhds (e.map_source hx))).differentiableAt
    (by simp)).hasFDerivAt.comp x
      (((he.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt)
  have heq : (e.symm ∘ e : ℂ → ℂ) =ᶠ[𝓝 x] id := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    exact e.left_inv hy
  exact hD.unique ((hasFDerivAt_id x).congr_of_eventuallyEq heq)

private theorem derivative_inverse_right (e : OpenPartialHomeomorph ℂ ℂ)
    (he : ContDiffOn ℝ ∞ e e.source) (hes : ContDiffOn ℝ ∞ e.symm e.target)
    {x : ℂ} (hx : x ∈ e.source) :
    (fderiv ℝ e x).comp (fderiv ℝ e.symm (e x)) = ContinuousLinearMap.id ℝ ℂ := by
  have h := derivative_inverse_left e.symm hes he (e.map_source hx)
  simpa only [OpenPartialHomeomorph.symm_symm, e.left_inv hx] using h

private theorem jacobian_ne_zero (e : OpenPartialHomeomorph ℂ ℂ)
    (he : ContDiffOn ℝ ∞ e e.source) (hes : ContDiffOn ℝ ∞ e.symm e.target)
    {x : ℂ} (hx : x ∈ e.source) : (fderiv ℝ e x).det ≠ 0 := by
  have hi := derivative_inverse_right e he hes hx
  have h := congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L.det) hi
  change LinearMap.det ((fderiv ℝ e x).toLinearMap.comp (fderiv ℝ e.symm (e x)).toLinearMap) =
    LinearMap.det (LinearMap.id : ℂ →ₗ[ℝ] ℂ) at h
  rw [LinearMap.det_comp, LinearMap.det_id] at h
  exact left_ne_zero_of_mul_eq_one h

private theorem clm_complex_apply (L : ℂ →L[ℝ] ℝ) (z : ℂ) :
    L z = z.re * L 1 + z.im * L Complex.I := by
  have he : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [he]
  simp only [map_add, map_smul, smul_eq_mul]

private theorem complex_inner (z w : ℂ) : inner ℝ z w = z.re * w.re + z.im * w.im := by
  rw [Complex.inner]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private theorem complex_det (L : ℂ →L[ℝ] ℂ) :
    L.det = (L 1).re * (L Complex.I).im - (L Complex.I).re * (L 1).im := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

private theorem jacobian_smoothOn (e : OpenPartialHomeomorph ℂ ℂ)
    (he : ContDiffOn ℝ ∞ e e.source) (hes : ContDiffOn ℝ ∞ e.symm e.target) :
    ContDiffOn ℝ ∞ (fun x ↦ |(fderiv ℝ e x).det|) e.source := by
  have hD := he.fderiv_of_isOpen e.open_source (m := ∞) (by simp)
  have h1 := hD.clm_apply (contDiffOn_const (c := (1 : ℂ)))
  have hI := hD.clm_apply (contDiffOn_const (c := Complex.I))
  have hd : ContDiffOn ℝ ∞ (fun x ↦ (fderiv ℝ e x).det) e.source := by
    simp_rw [complex_det]
    exact ((Complex.reCLM.contDiff.comp_contDiffOn h1).mul
      (Complex.imCLM.contDiff.comp_contDiffOn hI)).sub
      ((Complex.reCLM.contDiff.comp_contDiffOn hI).mul
        (Complex.imCLM.contDiff.comp_contDiffOn h1))
  exact hd.abs (fun x hx ↦ jacobian_ne_zero e he hes hx)

private def piola (e : OpenPartialHomeomorph ℂ ℂ) (a : ℂ) (x : ℂ) : ℂ :=
  |(fderiv ℝ e x).det| • fderiv ℝ e.symm (e x) a

private def chartDivergence (B : ℂ → ℂ) (x : ℂ) : ℝ :=
  (fderiv ℝ B x 1).re + (fderiv ℝ B x Complex.I).im

private theorem piola_smoothOn (e : OpenPartialHomeomorph ℂ ℂ)
    (he : ContDiffOn ℝ ∞ e e.source) (hes : ContDiffOn ℝ ∞ e.symm e.target) (a : ℂ) :
    ContDiffOn ℝ ∞ (piola e a) e.source := by
  exact (jacobian_smoothOn e he hes).smul
    (((hes.fderiv_of_isOpen e.open_target (m := ∞) (by simp)).comp he (fun _ hx ↦ e.map_source hx)).clm_apply
      (contDiffOn_const (c := a)))

private theorem chartDivergence_smoothOn {B : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hB : ContDiffOn ℝ ∞ B U) :
    ContDiffOn ℝ ∞ (chartDivergence B) U := by
  have hD := hB.fderiv_of_isOpen hU (m := ∞) (by simp)
  exact (Complex.reCLM.contDiff.comp_contDiffOn
    (hD.clm_apply (contDiffOn_const (c := (1 : ℂ))))).add
    (Complex.imCLM.contDiff.comp_contDiffOn (hD.clm_apply (contDiffOn_const (c := Complex.I))))

private def dirTest {U : TopologicalSpace.Opens ℂ} (ψ : TestFunction U ℝ ⊤) (a : ℂ) :
    TestFunction U ℝ ⊤ := TestFunction.lineDerivCLM ℝ a ψ

private theorem dirTest_apply {U : TopologicalSpace.Opens ℂ} (ψ : TestFunction U ℝ ⊤) (a x : ℂ) :
    dirTest ψ a x = fderiv ℝ (ψ : ℂ → ℝ) x a := by
  change TestFunction.fderivCLM ℝ ⊤ ⊤ ψ x a = _
  rw [TestFunction.fderivCLM_apply_of_le ψ (by simp)]

private def scalarComponent {U : TopologicalSpace.Opens ℂ} (V : TestFunction U ℂ ⊤)
    (L : ℂ →L[ℝ] ℝ) : TestFunction U ℝ ⊤ :=
  ⟨fun x ↦ L (V x), L.contDiff.comp V.contDiff,
    V.hasCompactSupport.comp_left (map_zero L),
    (tsupport_comp_subset (map_zero L) V).trans V.tsupport_subset⟩

private theorem scalarComponent_deriv {U : TopologicalSpace.Opens ℂ} (V : TestFunction U ℂ ⊤)
    (L : ℂ →L[ℝ] ℝ) (x a : ℂ) :
    fderiv ℝ (scalarComponent V L : ℂ → ℝ) x a = L (fderiv ℝ (V : ℂ → ℂ) x a) := by
  exact congrArg (fun T : ℂ →L[ℝ] ℝ ↦ T a)
    (L.hasFDerivAt.comp x ((V.contDiff.differentiable (by simp) x).hasFDerivAt)).fderiv

private theorem integrable_test_mul {U : TopologicalSpace.Opens ℂ} {u : ℂ → ℝ}
    (hu : IntegrableOn u U volume) (ψ : TestFunction U ℝ ⊤) :
    IntegrableOn (fun x ↦ u x * ψ x) U volume := by
  have h := (ψ.integrable_smul hu.locallyIntegrableOn).integrableOn (s := (U : Set ℂ))
  simpa only [smul_eq_mul, mul_comm] using h

private def weightedVector {U : TopologicalSpace.Opens ℂ} (θ : TestFunction U ℝ ⊤)
    (B : ℂ → ℂ) (hB : ContDiffOn ℝ ∞ B U) : TestFunction U ℂ ⊤ := by
  have hr := openExtend_regular U (tsupport (θ : ℂ → ℝ)) U.isOpen θ.hasCompactSupport θ.tsupport_subset
    (fun x ↦ θ x • B x) (θ.contDiff.contDiffOn.smul hB)
    (fun x _ hx ↦ by rw [image_eq_zero_of_notMem_tsupport hx, zero_smul])
  exact ⟨openExtend U (fun x ↦ θ x • B x), hr.1, hr.2.1, hr.2.2.trans θ.tsupport_subset⟩

private theorem weightedVector_eq {U : TopologicalSpace.Opens ℂ} (θ : TestFunction U ℝ ⊤)
    (B : ℂ → ℂ) (hB : ContDiffOn ℝ ∞ B U) {x : ℂ} (hx : x ∈ U) :
    weightedVector θ B hB x = θ x • B x := by
  change (U : Set ℂ).indicator (fun y ↦ θ y • B y) x = _
  exact indicator_of_mem hx _

private theorem weightedVector_divergence {U : TopologicalSpace.Opens ℂ}
    (θ : TestFunction U ℝ ⊤) (B : ℂ → ℂ) (hB : ContDiffOn ℝ ∞ B U)
    {x : ℂ} (hx : x ∈ U) :
    chartDivergence (weightedVector θ B hB) x =
      fderiv ℝ (θ : ℂ → ℝ) x (B x) + θ x * chartDivergence B x := by
  have heq : (weightedVector θ B hB : ℂ → ℂ) =ᶠ[𝓝 x] fun y ↦ θ y • B y := by
    filter_upwards [U.isOpen.mem_nhds hx] with y hy
    exact weightedVector_eq θ B hB hy
  have hθ := (θ.contDiff.differentiable (by simp) x).hasFDerivAt
  have hBx := (hB.contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have hd (a : ℂ) : fderiv ℝ (weightedVector θ B hB : ℂ → ℂ) x a =
      fderiv ℝ (θ : ℂ → ℝ) x a • B x + θ x • fderiv ℝ B x a := by
    rw [heq.fderiv_eq, fderiv_fun_smul hθ.differentiableAt hBx]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply]
    exact add_comm _ _
  dsimp only [chartDivergence]
  rw [hd, hd, clm_complex_apply (fderiv ℝ (θ : ℂ → ℝ) x) (B x)]
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im]
  ring

private theorem weak_vector_test {U : TopologicalSpace.Opens ℂ} {u : ℂ → ℝ} {G : ℂ → ℂ}
    (hu : IntegrableOn u U volume) (hG : IntegrableOn G U volume)
    (hw : ∀ (a : ℂ) (ψ : TestFunction U ℝ ⊤),
      (∫ x in U, u x * fderiv ℝ (ψ : ℂ → ℝ) x a) =
        -(∫ x in U, inner ℝ (G x) a * ψ x)) (V : TestFunction U ℂ ⊤) :
    IntegrableOn (fun x ↦ u x * chartDivergence V x) U volume ∧
      IntegrableOn (fun x ↦ inner ℝ (G x) (V x)) U volume ∧
      (∫ x in U, u x * chartDivergence V x) = -(∫ x in U, inner ℝ (G x) (V x)) := by
  let R := scalarComponent V Complex.reCLM
  let I := scalarComponent V Complex.imCLM
  have hR := integrable_test_mul hu (dirTest R 1)
  have hI := integrable_test_mul hu (dirTest I Complex.I)
  dsimp only [R, I] at hR hI
  simp only [dirTest_apply, scalarComponent_deriv] at hR hI
  change IntegrableOn (fun x ↦ u x * (fderiv ℝ (V : ℂ → ℂ) x 1).re) U volume at hR
  change IntegrableOn (fun x ↦ u x * (fderiv ℝ (V : ℂ → ℂ) x Complex.I).im) U volume at hI
  have hGre : IntegrableOn (fun x ↦ (G x).re) U volume := Complex.reCLM.integrable_comp hG
  have hGim : IntegrableOn (fun x ↦ (G x).im) U volume := Complex.imCLM.integrable_comp hG
  have hVR := integrable_test_mul hGre R
  have hVI := integrable_test_mul hGim I
  have hL : (fun x ↦ u x * chartDivergence V x) =
      (fun x ↦ u x * (fderiv ℝ (V : ℂ → ℂ) x 1).re) +
      (fun x ↦ u x * (fderiv ℝ (V : ℂ → ℂ) x Complex.I).im) := by
    funext x
    simp only [chartDivergence, mul_add, Pi.add_apply]
  have hRhs : (fun x ↦ inner ℝ (G x) (V x)) =
      (fun x ↦ (G x).re * R x) + (fun x ↦ (G x).im * I x) := by
    funext x
    exact complex_inner _ _
  have hiL : IntegrableOn (fun x ↦ u x * chartDivergence V x) U volume := by
    rw [hL]
    exact hR.add hI
  have hiR : IntegrableOn (fun x ↦ inner ℝ (G x) (V x)) U volume := by
    rw [hRhs]
    exact hVR.add hVI
  refine ⟨hiL, hiR, ?_⟩
  have h1 := hw 1 R
  have h2 := hw Complex.I I
  dsimp only [R, I] at h1 h2
  simp only [scalarComponent_deriv, complex_inner, Complex.one_re, Complex.one_im,
    mul_one, mul_zero, add_zero, Complex.I_re, Complex.I_im, zero_add] at h1 h2
  change (∫ x in U, u x * (fderiv ℝ (V : ℂ → ℂ) x 1).re) =
    -(∫ x in U, (G x).re * R x) at h1
  change (∫ x in U, u x * (fderiv ℝ (V : ℂ → ℂ) x Complex.I).im) =
    -(∫ x in U, (G x).im * I x) at h2
  rw [hL, hRhs]
  change (∫ x in U, u x * (fderiv ℝ (V : ℂ → ℂ) x 1).re +
    u x * (fderiv ℝ (V : ℂ → ℂ) x Complex.I).im) =
    -(∫ x in U, (G x).re * R x + (G x).im * I x)
  rw [integral_add hR hI, integral_add hVR hVI, h1, h2]
  ring

private theorem integrable_dirTest {U : TopologicalSpace.Opens ℂ}
    (ψ : TestFunction U ℝ ⊤) (a : ℂ) :
    Integrable (fun x ↦ fderiv ℝ (ψ : ℂ → ℝ) x a) volume := by
  have h := (dirTest ψ a).continuous.integrable_of_hasCompactSupport (μ := volume)
    (dirTest ψ a).hasCompactSupport
  have heq : (dirTest ψ a : ℂ → ℝ) = fun x ↦ fderiv ℝ (ψ : ℂ → ℝ) x a :=
    funext (dirTest_apply ψ a)
  rw [← heq]
  exact h

private theorem integral_dirTest_zero {U : TopologicalSpace.Opens ℂ}
    (ψ : TestFunction U ℝ ⊤) (a : ℂ) :
    (∫ x in U, fderiv ℝ (ψ : ℂ → ℝ) x a) = 0 := by
  have hg : Integrable (ψ : ℂ → ℝ) volume :=
    ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport
  have hi := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : ℂ ↦ (1 : ℝ)) (g := (ψ : ℂ → ℝ)) (v := a)
    (by
      simp only [fderiv_const_apply, zero_apply, zero_mul]
      change Integrable (0 : ℂ → ℝ) volume
      exact integrable_zero ℂ ℝ volume)
    (by simpa only [one_mul] using integrable_dirTest ψ a)
    (by simpa only [one_mul] using hg)
    (fun _ _ ↦ differentiableAt_const _)
    (fun x _ ↦ ψ.contDiff.differentiable (by simp) x)
  have heq : (∫ x in U, fderiv ℝ (ψ : ℂ → ℝ) x a) =
      ∫ x, fderiv ℝ (ψ : ℂ → ℝ) x a := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hz : dirTest ψ a x = 0 := (dirTest ψ a).zero_on_compl hx
    simpa only [dirTest_apply] using hz
  rw [heq]
  simpa only [one_mul, fderiv_const_apply, zero_apply, zero_mul, integral_zero, neg_zero] using hi

private theorem divergence_test_integral {U : TopologicalSpace.Opens ℂ}
    (V : TestFunction U ℂ ⊤) :
    IntegrableOn (chartDivergence V) U volume ∧ (∫ x in U, chartDivergence V x) = 0 := by
  let R := scalarComponent V Complex.reCLM
  let I := scalarComponent V Complex.imCLM
  have hR := (integrable_dirTest R 1).integrableOn (s := (U : Set ℂ))
  have hI := (integrable_dirTest I Complex.I).integrableOn (s := (U : Set ℂ))
  have heq (x : ℂ) : chartDivergence V x =
      fderiv ℝ (R : ℂ → ℝ) x 1 + fderiv ℝ (I : ℂ → ℝ) x Complex.I := by
    simp only [R, I, chartDivergence, scalarComponent_deriv]
    rfl
  constructor
  · have hi := hR.add hI
    change IntegrableOn (fun x ↦ fderiv ℝ (R : ℂ → ℝ) x 1 +
      fderiv ℝ (I : ℂ → ℝ) x Complex.I) U volume at hi
    rw [show chartDivergence V = fun x ↦ fderiv ℝ (R : ℂ → ℝ) x 1 +
      fderiv ℝ (I : ℂ → ℝ) x Complex.I from funext heq]
    exact hi
  · simp_rw [heq]
    rw [integral_add hR hI, integral_dirTest_zero, integral_dirTest_zero, add_zero]

private theorem pullbackTest_fderiv (e : OpenPartialHomeomorph ℂ ℂ)
    (he : ContDiffOn ℝ ∞ e e.source)
    (ψ : TestFunction ⟨e.target, e.open_target⟩ ℝ ⊤) {x : ℂ} (hx : x ∈ e.source) (a : ℂ) :
    fderiv ℝ (pullbackTest e he ψ : ℂ → ℝ) x a =
      fderiv ℝ (ψ : ℂ → ℝ) (e x) (fderiv ℝ e x a) := by
  have heq : (pullbackTest e he ψ : ℂ → ℝ) =ᶠ[𝓝 x] (ψ : ℂ → ℝ) ∘ e := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    exact pullbackTest_eq e he ψ hy
  have hd := ((ψ.contDiff.differentiable (by simp) (e x)).hasFDerivAt.comp x
    (((he.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt)).fderiv
  rw [heq.fderiv_eq, hd]
  rfl

private theorem integrable_target_iff (e : OpenPartialHomeomorph ℂ ℂ)
    (he : ContDiffOn ℝ ∞ e e.source) (f : ℂ → ℝ) :
    IntegrableOn f e.target volume ↔
      IntegrableOn (fun x ↦ |(fderiv ℝ e x).det| * f (e x)) e.source volume := by
  rw [← e.image_source_eq_target]
  exact integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume e.open_source.measurableSet
    (fun x hx ↦ ((he.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt) e.injOn f

private theorem piola_test_pairing (e : OpenPartialHomeomorph ℂ ℂ)
    (he : ContDiffOn ℝ ∞ e e.source) (hes : ContDiffOn ℝ ∞ e.symm e.target)
    (a : ℂ) (η : TestFunction ⟨e.source, e.open_source⟩ ℝ ⊤) :
    IntegrableOn (fun x ↦ fderiv ℝ (η : ℂ → ℝ) x (piola e a x)) e.source volume ∧
      (∫ x in e.source, fderiv ℝ (η : ℂ → ℝ) x (piola e a x)) = 0 := by
  let ψ := pullbackTest e.symm hes η
  have heq (x : ℂ) (hx : x ∈ e.source) :
      |(fderiv ℝ e x).det| * fderiv ℝ (ψ : ℂ → ℝ) (e x) a =
        fderiv ℝ (η : ℂ → ℝ) x (piola e a x) := by
    rw [pullbackTest_fderiv e.symm hes η (e.map_source hx), e.left_inv hx]
    simp only [piola, map_smul, smul_eq_mul]
    rfl
  have hi := (integrable_target_iff e he (fun y ↦ fderiv ℝ (ψ : ℂ → ℝ) y a)).mp
    (integrable_dirTest ψ a).integrableOn
  have hc := integral_target_eq_integral_abs_det_fderiv_smul volume (f := e)
    (fun x hx ↦ ((he.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt
      (by simp)).hasFDerivAt) (fun y ↦ fderiv ℝ (ψ : ℂ → ℝ) y a)
  have hcong : (∫ x in e.source, |(fderiv ℝ e x).det| * fderiv ℝ (ψ : ℂ → ℝ) (e x) a) =
      ∫ x in e.source, fderiv ℝ (η : ℂ → ℝ) x (piola e a x) :=
    setIntegral_congr_fun e.open_source.measurableSet heq
  exact ⟨hi.congr_fun heq e.open_source.measurableSet,
    hcong.symm.trans (hc.symm.trans (integral_dirTest_zero ψ a))⟩

private theorem piola_divergence_ae (e : OpenPartialHomeomorph ℂ ℂ)
    (he : ContDiffOn ℝ ∞ e e.source) (hes : ContDiffOn ℝ ∞ e.symm e.target) (a : ℂ) :
    ∀ᵐ x ∂volume, x ∈ e.source → chartDivergence (piola e a) x = 0 := by
  have hB := piola_smoothOn e he hes a
  have hloc := (chartDivergence_smoothOn e.open_source hB).continuousOn.locallyIntegrableOn
    (μ := volume) e.open_source.measurableSet
  apply e.open_source.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
  intro η hη hcη hsη
  let test : TestFunction ⟨e.source, e.open_source⟩ ℝ ⊤ := ⟨η,hη,hcη,hsη⟩
  let V := weightedVector test (piola e a) hB
  have hV := divergence_test_integral V
  have hP := piola_test_pairing e he hes a test
  have heq (x : ℂ) (hx : x ∈ e.source) :
      test x * chartDivergence (piola e a) x =
        chartDivergence V x - fderiv ℝ (test : ℂ → ℝ) x (piola e a x) := by
    rw [weightedVector_divergence test (piola e a) hB hx]
    ring
  have hVint : Integrable (fun x ↦ chartDivergence V x) (volume.restrict e.source) := hV.1
  have hVzero : (∫ x in e.source, chartDivergence V x) = 0 := hV.2
  have hzero : (∫ x in e.source, test x * chartDivergence (piola e a) x) = 0 := by
    rw [setIntegral_congr_fun e.open_source.measurableSet heq,
      integral_sub hVint hP.1, hVzero, hP.2, sub_zero]
  have hfull : (∫ x, test x * chartDivergence (piola e a) x) =
      ∫ x in e.source, test x * chartDivergence (piola e a) x := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [test.zero_on_compl hx, Pi.zero_apply, zero_mul]
  have hf := hfull.trans hzero
  change (∫ x, η x * chartDivergence (piola e a) x) = 0 at hf
  simpa only [smul_eq_mul] using hf

/-- Genuine compact-test weak gradient transport through a smooth planar chart. -/
theorem weak_gradient_comp_openPartialHomeomorph (e : OpenPartialHomeomorph ℂ ℂ)
    (he : ContDiffOn ℝ ∞ e e.source) (hes : ContDiffOn ℝ ∞ e.symm e.target)
    {u : ℂ → ℝ} {G : ℂ → ℂ} (hu : IntegrableOn u e.source volume)
    (hG : IntegrableOn G e.source volume)
    (hw : ∀ (a : ℂ) (η : TestFunction ⟨e.source, e.open_source⟩ ℝ ⊤),
      (∫ x in e.source, u x * fderiv ℝ (η : ℂ → ℝ) x a) =
        -(∫ x in e.source, inner ℝ (G x) a * η x))
    (a : ℂ) (ψ : TestFunction ⟨e.target, e.open_target⟩ ℝ ⊤) :
    IntegrableOn (fun y ↦ u (e.symm y) * fderiv ℝ (ψ : ℂ → ℝ) y a) e.target volume ∧
      IntegrableOn (fun y ↦ inner ℝ (G (e.symm y)) (fderiv ℝ e.symm y a) * ψ y) e.target volume ∧
      (∫ y in e.target, u (e.symm y) * fderiv ℝ (ψ : ℂ → ℝ) y a) =
        -(∫ y in e.target, inner ℝ (G (e.symm y)) (fderiv ℝ e.symm y a) * ψ y) := by
  let θ := pullbackTest e he ψ
  have hB := piola_smoothOn e he hes a
  let V := weightedVector θ (piola e a) hB
  have hV := weak_vector_test hu hG hw V
  let L : ℂ → ℝ := fun y ↦ u (e.symm y) * fderiv ℝ (ψ : ℂ → ℝ) y a
  let R : ℂ → ℝ := fun y ↦ inner ℝ (G (e.symm y)) (fderiv ℝ e.symm y a) * ψ y
  have hleft : (fun x ↦ u x * chartDivergence V x) =ᵐ[volume.restrict e.source]
      (fun x ↦ |(fderiv ℝ e x).det| * L (e x)) := by
    filter_upwards [ae_restrict_of_ae (piola_divergence_ae e he hes a),
      ae_restrict_mem e.open_source.measurableSet] with x hdiv hx
    have hcomp : fderiv ℝ e x (fderiv ℝ e.symm (e x) a) = a := by
      exact congrArg (fun T : ℂ →L[ℝ] ℂ ↦ T a) (derivative_inverse_right e he hes hx)
    rw [weightedVector_divergence θ (piola e a) hB hx, hdiv hx, mul_zero, add_zero,
      pullbackTest_fderiv e he ψ hx]
    simp only [piola, map_smul, hcomp, smul_eq_mul, L, e.left_inv hx]
    ring
  have hright : (fun x ↦ inner ℝ (G x) (V x)) =ᵐ[volume.restrict e.source]
      (fun x ↦ |(fderiv ℝ e x).det| * R (e x)) := by
    filter_upwards [ae_restrict_mem e.open_source.measurableSet] with x hx
    rw [weightedVector_eq θ (piola e a) hB hx, pullbackTest_eq e he ψ hx]
    simp only [piola, real_inner_smul_right, R, e.left_inv hx]
    ring
  have hLi : IntegrableOn L e.target volume :=
    (integrable_target_iff e he L).mpr (hV.1.congr hleft)
  have hRi : IntegrableOn R e.target volume :=
    (integrable_target_iff e he R).mpr (hV.2.1.congr hright)
  have hDF (x : ℂ) (hx : x ∈ e.source) : HasFDerivAt e (fderiv ℝ e x) x :=
    ((he.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hCL := integral_target_eq_integral_abs_det_fderiv_smul volume hDF L
  have hCR := integral_target_eq_integral_abs_det_fderiv_smul volume hDF R
  simp only [smul_eq_mul] at hCL hCR
  have hVeq : (∫ x in e.source, u x * chartDivergence V x) =
      -(∫ x in e.source, inner ℝ (G x) (V x)) := hV.2.2
  refine ⟨hLi,hRi, ?_⟩
  change (∫ y in e.target, L y) = -(∫ y in e.target, R y)
  rw [hCL, ← integral_congr_ae hleft, hVeq, integral_congr_ae hright, ← hCR]

end CriticalPoint
