module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Genuine vector-test weak-gradient integration by parts

Let `w : ℂ → ℝ` and `G : ℂ → ℂ` be integrable on an open set `Ω`. Assume
that `G` is the actual weak gradient of `w`, expressed by integration by parts
against every constant real direction and every scalar smooth compact test.
Then every genuine `V : TestFunction Ω ℂ ⊤` satisfies
`∫Ω w * trace ℝ ℂ (fderiv ℝ V).toLinearMap = -∫Ω inner ℝ G V`.
The trace is the actual real Euclidean divergence, not the complex trace or a
replacement coordinate definition. No differentiability of `w` or `G`, finite
volume of `Ω`, or vector-test identity is assumed.

Postcompose `V` with the fixed real inner-product functionals for the
orthonormal directions `1, I`. These are its genuine real and imaginary
component tests, with C∞ regularity and support preserved by
`TestFunction.postcompCLM`. The actual continuous-linear chain rule computes
their derivatives. `LinearMap.trace_eq_sum_inner` in the real orthonormal
basis `Complex.orthonormalBasisOneI` then gives the two terms of the real
trace, with no symmetry assumption on the derivative. The basis's
`sum_inner_mul_inner` reconstructs the vector pairing. Smooth derivative
tests at infinity/infinity explicitly satisfy the derivative-order condition;
the zero fallback is not used. Compact tests times L1 data are genuinely
integrable, including the derivative tests and the two scalar components of
`G`. Thus both integral additions are justified before applying and summing
the two constant-direction weak-gradient identities.

This supplies the nonconstant vector-test transfer needed for the angular
generator before the polar weak-derivative and Sobolev circle-slicing argument
in Gu–Yau, Theorem 5.3 (`critical-points.pdf`, pp. 17–18; extraction 905–923).
It does not itself prove polar pullback or slicing, or derive the original
weak-gradient identities from a sequence. Canonical complex Lebesgue volume
is retained throughout.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

open MeasureTheory Set

namespace CriticalPoint

private noncomputable def vectorTest_component {Ω : TopologicalSpace.Opens ℂ}
    (e : ℂ) (V : TestFunction Ω ℂ ⊤) : TestFunction Ω ℝ ⊤ :=
  TestFunction.postcompCLM (innerSL ℝ e) V

private theorem vectorTest_component_coe {Ω : TopologicalSpace.Opens ℂ}
    (e : ℂ) (V : TestFunction Ω ℂ ⊤) :
    (vectorTest_component e V : ℂ → ℝ) = fun x ↦ inner ℝ e (V x) := by
  simp only [vectorTest_component, TestFunction.postcompCLM_apply,
    Function.comp_def, coe_innerSL_apply]

private theorem vectorTest_component_fderiv {Ω : TopologicalSpace.Opens ℂ}
    (e : ℂ) (V : TestFunction Ω ℂ ⊤) (x v : ℂ) :
    fderiv ℝ (vectorTest_component e V : ℂ → ℝ) x v =
      inner ℝ e (fderiv ℝ (V : ℂ → ℂ) x v) := by
  have hV : DifferentiableAt ℝ (V : ℂ → ℂ) x :=
    V.contDiff.differentiable (by simp) x
  have h := (innerSL ℝ e).hasFDerivAt.comp x hV.hasFDerivAt
  have h' : fderiv ℝ (fun y ↦ inner ℝ e (V y)) x =
      (innerSL ℝ e).comp (fderiv ℝ (V : ℂ → ℂ) x) := by
    simpa only [Function.comp_def, coe_innerSL_apply] using h.fderiv
  rw [vectorTest_component_coe, h']
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]

private theorem vectorTest_trace {Ω : TopologicalSpace.Opens ℂ}
    (V : TestFunction Ω ℂ ⊤) (x : ℂ) :
    LinearMap.trace ℝ ℂ ((fderiv ℝ (V : ℂ → ℂ) x).toLinearMap) =
      fderiv ℝ (vectorTest_component 1 V : ℂ → ℝ) x 1 +
      fderiv ℝ (vectorTest_component Complex.I V : ℂ → ℝ) x Complex.I := by
  rw [vectorTest_component_fderiv, vectorTest_component_fderiv]
  simpa [Fin.sum_univ_two] using
    LinearMap.trace_eq_sum_inner (fderiv ℝ (V : ℂ → ℂ) x).toLinearMap
      Complex.orthonormalBasisOneI

private theorem vectorTest_inner {Ω : TopologicalSpace.Opens ℂ}
    (z : ℂ) (V : TestFunction Ω ℂ ⊤) (x : ℂ) :
    inner ℝ z 1 * vectorTest_component 1 V x +
      inner ℝ z Complex.I * vectorTest_component Complex.I V x = inner ℝ z (V x) := by
  simpa [vectorTest_component_coe, Fin.sum_univ_two] using
    Complex.orthonormalBasisOneI.sum_inner_mul_inner z (V x)

private theorem vectorTest_integrable_mul {Ω : TopologicalSpace.Opens ℂ}
    {a : ℂ → ℝ} (ha : IntegrableOn a (Ω : Set ℂ)) (ψ : TestFunction Ω ℝ ⊤) :
    IntegrableOn (fun x ↦ a x * ψ x) (Ω : Set ℂ) := by
  have h : Integrable (fun x ↦ ψ x * a x) := by
    simpa only [smul_eq_mul] using ψ.integrable_smul ha.locallyIntegrableOn
  simpa only [mul_comm] using h.integrableOn

private theorem vectorTest_integrable_mul_fderiv {Ω : TopologicalSpace.Opens ℂ}
    {a : ℂ → ℝ} (ha : IntegrableOn a (Ω : Set ℂ))
    (ψ : TestFunction Ω ℝ ⊤) (v : ℂ) :
    IntegrableOn (fun x ↦ a x * fderiv ℝ (ψ : ℂ → ℝ) x v) (Ω : Set ℂ) := by
  have h := vectorTest_integrable_mul ha
    (TestFunction.lineDerivCLM ℝ v ψ : TestFunction Ω ℝ ⊤)
  simpa only [TestFunction.lineDerivCLM_eq_fderivCLM,
    TestFunction.fderivCLM_apply_of_le (𝕜 := ℝ) ψ (by simp)] using h

/-- The actual weak gradient gives integration by parts against genuine vector tests. -/
theorem integral_mul_divergence_test_eq_neg_inner
    {Ω : TopologicalSpace.Opens ℂ} {w : ℂ → ℝ} {G : ℂ → ℂ}
    (hw : IntegrableOn w (Ω : Set ℂ) volume)
    (hG : IntegrableOn G (Ω : Set ℂ) volume)
    (hgrad : ∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), w x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (Ω : Set ℂ), inner ℝ (G x) v * ψ x)) :
    ∀ V : TestFunction Ω ℂ ⊤,
      (∫ x in (Ω : Set ℂ), w x *
        LinearMap.trace ℝ ℂ ((fderiv ℝ (V : ℂ → ℂ) x).toLinearMap)) =
      -(∫ x in (Ω : Set ℂ), inner ℝ (G x) (V x)) := by
  intro V
  have hw1 := vectorTest_integrable_mul_fderiv hw (vectorTest_component 1 V) 1
  have hwI := vectorTest_integrable_mul_fderiv hw
    (vectorTest_component Complex.I V) Complex.I
  have hG1 := vectorTest_integrable_mul (hG.inner_const (𝕜 := ℝ) (1 : ℂ))
    (vectorTest_component 1 V)
  have hGI := vectorTest_integrable_mul (hG.inner_const (𝕜 := ℝ) Complex.I)
    (vectorTest_component Complex.I V)
  calc
    _ = (∫ x in (Ω : Set ℂ),
          w x * fderiv ℝ (vectorTest_component 1 V : ℂ → ℝ) x 1) +
        (∫ x in (Ω : Set ℂ),
          w x * fderiv ℝ (vectorTest_component Complex.I V : ℂ → ℝ) x Complex.I) := by
      simp_rw [vectorTest_trace V, mul_add]
      exact integral_add hw1 hwI
    _ = -(∫ x in (Ω : Set ℂ), inner ℝ (G x) 1 * vectorTest_component 1 V x) +
        -(∫ x in (Ω : Set ℂ), inner ℝ (G x) Complex.I * vectorTest_component Complex.I V x) := by
      rw [hgrad 1 (vectorTest_component 1 V), hgrad Complex.I (vectorTest_component Complex.I V)]
    _ = -(∫ x in (Ω : Set ℂ),
        inner ℝ (G x) 1 * vectorTest_component 1 V x +
        inner ℝ (G x) Complex.I * vectorTest_component Complex.I V x) := by
      rw [← neg_add, integral_add hG1 hGI]
    _ = -(∫ x in (Ω : Set ℂ), inner ℝ (G x) (V x)) := by
      congr 1
      apply setIntegral_congr_fun Ω.isOpen.measurableSet
      intro x _
      exact vectorTest_inner (G x) V x

end CriticalPoint
