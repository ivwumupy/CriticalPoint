module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# From weak gradient and divergence identities to Laplacian tests

Let `w : ℂ → ℝ` and `G : ℂ → ℂ` be integrable on an open set `Ω`. Assume
that `G` is the actual weak gradient of `w` in the integration-by-parts sense
against every constant real direction and every smooth compactly supported
test function on `Ω`. If every actual gradient-test pairing with `G` is zero,
then the integral of `w` against the actual Laplacian of every such test is
zero. No differentiability or harmonicity of `w` is assumed, and `Ω` need not
have finite volume.

For a test `φ`, form the genuine derivative tests `ψ₁ = D₁φ` and `ψᵢ = Dᵢφ`
using `TestFunction.lineDerivCLM` at orders infinity/infinity. The order
condition is discharged explicitly in the coe-to-fderiv identity; the
operator's zero fallback is not used. The real orthonormal directions `1, I`
give `Δφ = D₁ψ₁ + Dᵢψᵢ` by the complex-plane Laplacian trace formula.
Compact smooth tests times the L1 data are genuinely integrable, including
the second derivative tests and both scalar components of `G`; these facts
justify both uses of integral additivity. Applying the two weak-gradient
identities and real-linear decomposition identifies the result with the
negative of the assumed divergence test, hence zero.

This is the transfer from the gradient pairing to the Weyl-test premise in
Gu–Yau, Theorem 5.4 (`critical-points.pdf`, p. 19; extraction lines 1030–1035).
It does not construct the weak gradient, derive the zero pairing from the
original sequence, or prove Weyl regularity. Those are separate prerequisites
and the subsequent regularity assembly.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

open MeasureTheory Set Laplacian

namespace CriticalPoint

private noncomputable def weakHarmonic_dir {Ω : TopologicalSpace.Opens ℂ}
    (v : ℂ) (φ : TestFunction Ω ℝ ⊤) : TestFunction Ω ℝ ⊤ :=
  TestFunction.lineDerivCLM ℝ v φ

private theorem weakHarmonic_dir_coe {Ω : TopologicalSpace.Opens ℂ}
    (v : ℂ) (φ : TestFunction Ω ℝ ⊤) :
    (weakHarmonic_dir v φ : ℂ → ℝ) = fun x ↦ fderiv ℝ φ x v := by
  ext x
  change (TestFunction.lineDerivCLM ℝ v φ : TestFunction Ω ℝ ⊤) x = fderiv ℝ φ x v
  rw [TestFunction.lineDerivCLM_eq_fderivCLM,
    TestFunction.fderivCLM_apply_of_le (𝕜 := ℝ) φ (by simp)]

private theorem weakHarmonic_test_mul {Ω : TopologicalSpace.Opens ℂ}
    {a : ℂ → ℝ} (ha : IntegrableOn a (Ω : Set ℂ)) (ψ : TestFunction Ω ℝ ⊤) :
    IntegrableOn (fun x ↦ a x * ψ x) (Ω : Set ℂ) := by
  have h : Integrable (fun x ↦ ψ x * a x) := by
    simpa only [smul_eq_mul] using ψ.integrable_smul ha.locallyIntegrableOn
  simpa only [mul_comm] using h.integrableOn

private theorem weakHarmonic_laplacian_dirs {Ω : TopologicalSpace.Opens ℂ}
    (φ : TestFunction Ω ℝ ⊤) :
    Δ (φ : ℂ → ℝ) = fun x ↦
      weakHarmonic_dir 1 (weakHarmonic_dir 1 φ) x +
      weakHarmonic_dir Complex.I (weakHarmonic_dir Complex.I φ) x := by
  have hf' : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ φ) := φ.contDiff.fderiv_right (by simp)
  have hfd : Differentiable ℝ (fderiv ℝ φ) := hf'.differentiable (by simp)
  simp_rw [weakHarmonic_dir_coe]
  ext x
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  change iteratedFDeriv ℝ 2 φ x ![1, 1] +
      iteratedFDeriv ℝ 2 φ x ![Complex.I, Complex.I] =
    fderiv ℝ (fun y ↦ fderiv ℝ φ y 1) x 1 +
      fderiv ℝ (fun y ↦ fderiv ℝ φ y Complex.I) x Complex.I
  simp [iteratedFDeriv_two_apply,
    fderiv_clm_apply (hfd x) (differentiableAt_const (1 : ℂ)),
    fderiv_clm_apply (hfd x) (differentiableAt_const Complex.I)]

/-- Smooth compact tests have compactly supported Laplacians in the same open set. -/
theorem laplacianTest_zero_outside {Ω : TopologicalSpace.Opens ℂ}
    (φ : TestFunction Ω ℝ ⊤) {x : ℂ} (hx : x ∉ Ω) : Δ (φ : ℂ → ℝ) x = 0 := by
  rw [weakHarmonic_laplacian_dirs]
  simp only [TestFunction.zero_on_compl _ hx, Pi.zero_apply, add_zero]

theorem integrableOn_mul_laplacianTest {Ω : TopologicalSpace.Opens ℂ} {w : ℂ → ℝ}
    (hw : IntegrableOn w (Ω : Set ℂ)) (φ : TestFunction Ω ℝ ⊤) :
    IntegrableOn (fun x ↦ w x * Δ (φ : ℂ → ℝ) x) (Ω : Set ℂ) := by
  rw [weakHarmonic_laplacian_dirs]
  simp_rw [mul_add]
  exact (weakHarmonic_test_mul hw (weakHarmonic_dir 1 (weakHarmonic_dir 1 φ))).add
    (weakHarmonic_test_mul hw (weakHarmonic_dir Complex.I (weakHarmonic_dir Complex.I φ)))

private theorem weakHarmonic_apply_dirs (L : ℂ →L[ℝ] ℝ) (z : ℂ) :
    L z = inner ℝ z 1 * L 1 + inner ℝ z Complex.I * L Complex.I := by
  have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    apply Complex.ext <;> simp
  calc
    L z = L (z.re • (1 : ℂ) + z.im • Complex.I) := congrArg L hz
    _ = _ := by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      simp [Complex.inner]

/-- Integration by parts for a weak gradient against the Laplacian of a test. -/
theorem integral_laplacian_eq_neg_gradient_test
    {Ω : TopologicalSpace.Opens ℂ} {w : ℂ → ℝ} {G : ℂ → ℂ}
    (hw : IntegrableOn w (Ω : Set ℂ)) (hG : IntegrableOn G (Ω : Set ℂ))
    (hgrad : ∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), w x * fderiv ℝ ψ x v) =
        -(∫ x in (Ω : Set ℂ), inner ℝ (G x) v * ψ x)) (φ : TestFunction Ω ℝ ⊤) :
    (∫ x in (Ω : Set ℂ), w x * Δ (φ : ℂ → ℝ) x) =
      -(∫ x in (Ω : Set ℂ), fderiv ℝ φ x (G x)) := by
  have h1 := hgrad 1 (weakHarmonic_dir 1 φ)
  have hI := hgrad Complex.I (weakHarmonic_dir Complex.I φ)
  have hw1 := weakHarmonic_test_mul hw (weakHarmonic_dir 1 (weakHarmonic_dir 1 φ))
  have hwI := weakHarmonic_test_mul hw
    (weakHarmonic_dir Complex.I (weakHarmonic_dir Complex.I φ))
  have hG1 := weakHarmonic_test_mul (hG.inner_const (𝕜 := ℝ) (1 : ℂ))
    (weakHarmonic_dir 1 φ)
  have hGI := weakHarmonic_test_mul (hG.inner_const (𝕜 := ℝ) Complex.I)
    (weakHarmonic_dir Complex.I φ)
  calc
    _ = (∫ x in (Ω : Set ℂ), w x * weakHarmonic_dir 1 (weakHarmonic_dir 1 φ) x) +
        (∫ x in (Ω : Set ℂ),
          w x * weakHarmonic_dir Complex.I (weakHarmonic_dir Complex.I φ) x) := by
      rw [weakHarmonic_laplacian_dirs φ]
      simp_rw [mul_add]
      exact integral_add hw1 hwI
    _ = -(∫ x in (Ω : Set ℂ), inner ℝ (G x) 1 * weakHarmonic_dir 1 φ x) +
        -(∫ x in (Ω : Set ℂ), inner ℝ (G x) Complex.I * weakHarmonic_dir Complex.I φ x) := by
      simpa only [weakHarmonic_dir_coe] using congrArg₂ (fun a b : ℝ ↦ a + b) h1 hI
    _ = -(∫ x in (Ω : Set ℂ),
        inner ℝ (G x) 1 * weakHarmonic_dir 1 φ x +
        inner ℝ (G x) Complex.I * weakHarmonic_dir Complex.I φ x) := by
      rw [← neg_add, integral_add hG1 hGI]
    _ = -(∫ x in (Ω : Set ℂ), fderiv ℝ φ x (G x)) := by
      congr 1
      apply setIntegral_congr_fun Ω.isOpen.measurableSet
      intro x _
      dsimp only
      simp only [weakHarmonic_dir_coe]
      exact (weakHarmonic_apply_dirs (fderiv ℝ φ x) (G x)).symm

/-- Actual weak-gradient and zero-divergence tests imply actual weak Laplacian tests. -/
theorem integral_laplacian_eq_zero_of_weak_gradient_divergence
    {Ω : TopologicalSpace.Opens ℂ} {w : ℂ → ℝ} {G : ℂ → ℂ}
    (hw : IntegrableOn w (Ω : Set ℂ)) (hG : IntegrableOn G (Ω : Set ℂ))
    (hgrad : ∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), w x * fderiv ℝ ψ x v) =
        -(∫ x in (Ω : Set ℂ), inner ℝ (G x) v * ψ x))
    (hdiv : ∀ ψ : TestFunction Ω ℝ ⊤,
      (∫ x in (Ω : Set ℂ), fderiv ℝ ψ x (G x)) = 0) :
    ∀ φ : TestFunction Ω ℝ ⊤,
      (∫ x in (Ω : Set ℂ), w x * Δ (φ : ℂ → ℝ) x) = 0 := by
  intro φ
  rw [integral_laplacian_eq_neg_gradient_test hw hG hgrad φ, hdiv, neg_zero]

end CriticalPoint
