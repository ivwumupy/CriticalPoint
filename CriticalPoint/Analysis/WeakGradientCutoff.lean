module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Genuine weak-gradient localization by a compact smooth cutoff

For an L1 scalar `w` and L1 vector field `G` on an open subset of the real
complex plane, assume the genuine scalar compact-test identities saying that
`G` is the weak gradient of `w`. A compact smooth test `χ` supported in that
open set gives globally L1 zero-extended fields `W = χ w₀` and
`H = χ G₀ + w₀ grad χ`, with the actual global weak-gradient identity.
The gradient of `χ` is the real Riesz inverse of its actual Fréchet derivative.
No finite-volume, nonempty-domain, original continuity, or output-integrability
assumption is needed.

The actual derivative test and Riesz postcomposition make `grad χ` a genuine
compact smooth test, hence bounded. True L1 zero extensions therefore give
integrability of both terms of `H`. Multiply an arbitrary global test by `χ`
to obtain a genuine test on the original open set. The actual derivative
product rule and Riesz equality then split the original weak identity into
integrable terms; rearranging gives the global identity, with no boundary term.

This is the cutoff step for local mollification and compactness arguments in
Gu–Yau, `critical-points.pdf`, §4, Proposition 4.1, and the weak-gradient bootstrap
in §5. It does not supply weak data from the eigenfunction sequence or assert
Sobolev compactness or either final surface theorem.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

open MeasureTheory Set

namespace CriticalPoint

private noncomputable def cutoffGradientTest {Ω : TopologicalSpace.Opens ℂ}
    (χ : TestFunction Ω ℝ ⊤) : TestFunction Ω ℂ ⊤ :=
  TestFunction.postcompCLM (InnerProductSpace.toDual ℝ ℂ).symm.toContinuousLinearMap
    (TestFunction.fderivCLM ℝ ⊤ ⊤ χ)

private theorem cutoffGradientTest_apply {Ω : TopologicalSpace.Opens ℂ}
    (χ : TestFunction Ω ℝ ⊤) (x : ℂ) :
    cutoffGradientTest χ x =
      (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ (χ : ℂ → ℝ) x) := by
  change (InnerProductSpace.toDual ℝ ℂ).symm (TestFunction.fderivCLM ℝ ⊤ ⊤ χ x) = _
  rw [TestFunction.fderivCLM_apply_of_le χ (by simp)]

private theorem cutoffTest_mul_fderiv {Ω : TopologicalSpace.Opens ℂ}
    (χ : TestFunction Ω ℝ ⊤) (ψ : TestFunction (⊤ : TopologicalSpace.Opens ℂ) ℝ ⊤)
    (x v : ℂ) :
    fderiv ℝ (fun y ↦ χ y * ψ y) x v =
      χ x * fderiv ℝ (ψ : ℂ → ℝ) x v + ψ x * fderiv ℝ (χ : ℂ → ℝ) x v := by
  change fderiv ℝ ((χ : ℂ → ℝ) * (ψ : ℂ → ℝ)) x v = _
  rw [fderiv_mul (χ.contDiff.differentiable (by simp) x)
    (ψ.contDiff.differentiable (by simp) x)]
  simp only [add_apply, smul_apply, smul_eq_mul]

/-- A genuine compact smooth cutoff gives globally integrable scalar and vector
fields satisfying the actual global weak-gradient identity. -/
theorem integrable_weakGradient_cutoff
    {Ω : TopologicalSpace.Opens ℂ} {w : ℂ → ℝ} {G : ℂ → ℂ}
    (hw : IntegrableOn w (Ω : Set ℂ) volume)
    (hG : IntegrableOn G (Ω : Set ℂ) volume)
    (hgrad : ∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), w x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (Ω : Set ℂ), inner ℝ (G x) v * ψ x))
    (χ : TestFunction Ω ℝ ⊤) :
    let W : ℂ → ℝ := fun x ↦ χ x * (Ω : Set ℂ).indicator w x
    let H : ℂ → ℂ := fun x ↦ χ x • (Ω : Set ℂ).indicator G x +
      (Ω : Set ℂ).indicator w x •
        (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ (χ : ℂ → ℝ) x)
    Integrable W volume ∧ Integrable H volume ∧
      ∀ (v : ℂ) (ψ : TestFunction (⊤ : TopologicalSpace.Opens ℂ) ℝ ⊤),
        (∫ x, W x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
          -(∫ x, inner ℝ (H x) v * ψ x) := by
  classical
  dsimp only
  let w₀ : ℂ → ℝ := (Ω : Set ℂ).indicator w
  let G₀ : ℂ → ℂ := (Ω : Set ℂ).indicator G
  have hw₀ : Integrable w₀ volume := hw.integrable_indicator Ω.isOpen.measurableSet
  have hG₀ : Integrable G₀ volume := hG.integrable_indicator Ω.isOpen.measurableSet
  have hgχ : MemLp (fun x ↦
      (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ (χ : ℂ → ℝ) x)) ⊤ volume := by
    have heq : (cutoffGradientTest χ : ℂ → ℂ) = fun x ↦
        (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ (χ : ℂ → ℝ) x) :=
      funext (cutoffGradientTest_apply χ)
    rw [← heq]
    exact (cutoffGradientTest χ).memLp_top
  have hW : Integrable (fun x ↦ χ x * w₀ x) volume :=
    hw₀.mul_of_top_right χ.memLp_top
  have hχG : Integrable (fun x ↦ χ x • G₀ x) volume :=
    hG₀.smul_of_top_right χ.memLp_top
  have hwgχ : Integrable (fun x ↦ w₀ x •
      (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ (χ : ℂ → ℝ) x)) volume :=
    hw₀.smul_of_top_left hgχ
  refine ⟨hW, hχG.add hwgχ, ?_⟩
  intro v ψ
  let φ : TestFunction Ω ℝ ⊤ :=
    ⟨fun x ↦ χ x * ψ x, χ.contDiff.mul ψ.contDiff,
      χ.hasCompactSupport.mul_right, tsupport_mul_subset_left.trans χ.tsupport_subset⟩
  have htest : (∫ x, w₀ x * fderiv ℝ (φ : ℂ → ℝ) x v) =
      -(∫ x, inner ℝ (G₀ x) v * φ x) := by
    have hleft : (∫ x, w₀ x * fderiv ℝ (φ : ℂ → ℝ) x v) =
        ∫ x in (Ω : Set ℂ), w x * fderiv ℝ (φ : ℂ → ℝ) x v := by
      rw [← integral_indicator Ω.isOpen.measurableSet]
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x ∈ (Ω : Set ℂ) <;> simp [w₀, hx]
    have hright : (∫ x, inner ℝ (G₀ x) v * φ x) =
        ∫ x in (Ω : Set ℂ), inner ℝ (G x) v * φ x := by
      rw [← integral_indicator Ω.isOpen.measurableSet]
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x ∈ (Ω : Set ℂ) <;> simp [G₀, hx]
    rw [hleft, hright]
    exact hgrad v φ
  have hdψ : MemLp (fun x ↦ fderiv ℝ (ψ : ℂ → ℝ) x v) ⊤ volume := by
    let dψ : TestFunction (⊤ : TopologicalSpace.Opens ℂ) ℝ ⊤ :=
      TestFunction.lineDerivCLM ℝ v ψ
    have heq : (dψ : ℂ → ℝ) = fun x ↦ fderiv ℝ (ψ : ℂ → ℝ) x v := by
      funext x
      simp only [dψ, TestFunction.lineDerivCLM_eq_fderivCLM,
        TestFunction.fderivCLM_apply_of_le (𝕜 := ℝ) ψ (by simp)]
    rw [← heq]
    exact dψ.memLp_top
  have hA : Integrable (fun x ↦ (χ x * w₀ x) *
      fderiv ℝ (ψ : ℂ → ℝ) x v) volume := hW.mul_of_top_left hdψ
  have hB : Integrable (fun x ↦ inner ℝ (w₀ x •
      (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ (χ : ℂ → ℝ) x)) v * ψ x) volume :=
    (hwgχ.inner_const (𝕜 := ℝ) v).mul_of_top_left ψ.memLp_top
  have hC : Integrable (fun x ↦ inner ℝ (χ x • G₀ x) v * ψ x) volume :=
    (hχG.inner_const (𝕜 := ℝ) v).mul_of_top_left ψ.memLp_top
  have hleft : (∫ x, w₀ x * fderiv ℝ (φ : ℂ → ℝ) x v) =
      (∫ x, (χ x * w₀ x) * fderiv ℝ (ψ : ℂ → ℝ) x v) +
      ∫ x, inner ℝ (w₀ x •
        (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ (χ : ℂ → ℝ) x)) v * ψ x := by
    rw [← integral_add hA hB]
    apply integral_congr_ae
    filter_upwards with x
    change w₀ x * fderiv ℝ (fun y ↦ χ y * ψ y) x v = _
    rw [cutoffTest_mul_fderiv, real_inner_smul_left, InnerProductSpace.toDual_symm_apply]
    ring
  have hright : (∫ x, inner ℝ (G₀ x) v * φ x) =
      ∫ x, inner ℝ (χ x • G₀ x) v * ψ x := by
    apply integral_congr_ae
    filter_upwards with x
    change inner ℝ (G₀ x) v * (χ x * ψ x) = _
    rw [real_inner_smul_left]
    ring
  rw [hleft, hright] at htest
  calc
    (∫ x, (χ x * w₀ x) * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x, inner ℝ (χ x • G₀ x) v * ψ x) -
        ∫ x, inner ℝ (w₀ x •
          (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ (χ : ℂ → ℝ) x)) v * ψ x := by
      linarith
    _ = _ := by
      simp_rw [inner_add_left, add_mul]
      rw [integral_add hC hB]
      ring

end CriticalPoint
