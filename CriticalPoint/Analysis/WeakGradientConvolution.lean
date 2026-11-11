module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Actual convolution derivatives from weak-gradient tests

An L1 real w and an L1 planar field G satisfy the genuine constant-direction
weak-gradient identities on an open set Ω. A real C∞ compact kernel κ has
support in the closed radius-ε ball at 0; the corresponding closed ball at x
lies in Ω. The convolution of the zero extension of w with κ has an actual
Fréchet derivative at x, equal to the real Riesz functional of κ convolved
with the zero extension of G. Both convolutions use real scalar multiplication.
No continuity of w or G, harmonicity, kernel sign, normalization, or positivity
of ε is assumed.

Differentiate on the compact kernel side using the actual convolution theorem.
The reflected kernel y ↦ κ(x-y) is a genuine test on Ω by the closed-ball
support bound. Its chain-rule minus sign cancels the weak-gradient minus sign.
Measurable zero extensions identify the integrals, and scalar convolution
symmetry plus the continuous real inner-product functional identify the vector
convolution. Its integrability is proved, not inferred from a default integral.

This is the first-order distributional mollification ingredient for bounded
weak-gradient regularity and the Q bootstrap following Gu–Yau, Theorem 5.4,
p. 19 (source extraction lines 1035–1038). It does not produce weak-gradient
data from the original sequence or prove either final surface theorem.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

open MeasureTheory Set Metric ContinuousLinearMap
open scoped Convolution Topology

namespace CriticalPoint

private theorem weakGradientConvolution_reflect_support {κ : ℂ → ℝ} {ε : ℝ}
    (hκsupport : tsupport κ ⊆ closedBall (0 : ℂ) ε) (x : ℂ) :
    tsupport (fun y ↦ κ (x - y)) ⊆ closedBall x ε := by
  intro y hy
  have hy' : x - y ∈ tsupport κ :=
    tsupport_comp_subset_preimage κ
      (show Continuous (fun y : ℂ ↦ x - y) from continuous_const.sub continuous_id) hy
  have hnorm : ‖x - y‖ ≤ ε := by
    simpa only [mem_closedBall, dist_zero_right] using hκsupport hy'
  change dist y x ≤ ε
  rw [dist_comm y x, dist_eq_norm]
  exact hnorm

private theorem weakGradientConvolution_fderiv_reflect {κ : ℂ → ℝ}
    (hκ : Differentiable ℝ κ) (x y v : ℂ) :
    fderiv ℝ (fun z ↦ κ (x - z)) y v = -(fderiv ℝ κ (x - y) v) := by
  have h := (hκ (x - y)).hasFDerivAt.comp y ((hasFDerivAt_id y).const_sub x)
  simpa [Function.comp_def] using congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L v) h.fderiv

private theorem weakGradientConvolution_inner_convolution {κ : ℂ → ℝ} {G : ℂ → ℂ}
    (hG : LocallyIntegrable G volume) (hκcompact : HasCompactSupport κ)
    (hκcont : Continuous κ) (x v : ℂ) :
    inner ℝ ((κ ⋆[lsmul ℝ ℝ, volume] G) x) v =
      (κ ⋆[lsmul ℝ ℝ, volume] fun y ↦ inner ℝ (G y) v) x := by
  have hint : Integrable (fun y : ℂ ↦ κ y • G (x - y)) volume :=
    hκcompact.convolutionExists_left (lsmul ℝ ℝ) hκcont hG x
  change inner ℝ (∫ y, κ y • G (x - y)) v =
    ∫ y, κ y * inner ℝ (G (x - y)) v
  calc
    _ = inner ℝ v (∫ y, κ y • G (x - y)) := real_inner_comm _ _
    _ = ∫ y, inner ℝ v (κ y • G (x - y)) :=
      ((innerSL ℝ v).integral_comp_comm hint).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with y
      rw [inner_smul_right, real_inner_comm v (G (x - y))]

/-- Genuine weak-gradient tests identify the actual Fréchet derivative of a compact-kernel
convolution with the real Riesz functional of the convolved weak gradient. -/
theorem hasFDerivAt_convolution_of_weak_gradient
    {Ω : TopologicalSpace.Opens ℂ} {w κ : ℂ → ℝ} {G : ℂ → ℂ} {x : ℂ} {ε : ℝ}
    (hw : IntegrableOn w (Ω : Set ℂ) volume)
    (hG : IntegrableOn G (Ω : Set ℂ) volume)
    (hgrad : ∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ y in (Ω : Set ℂ), w y * fderiv ℝ (ψ : ℂ → ℝ) y v) =
        -(∫ y in (Ω : Set ℂ), inner ℝ (G y) v * ψ y))
    (hκsmooth : ContDiff ℝ (⊤ : ℕ∞) κ)
    (hκcompact : HasCompactSupport κ)
    (hκsupport : tsupport κ ⊆ closedBall (0 : ℂ) ε)
    (hclosed : closedBall x ε ⊆ (Ω : Set ℂ)) :
    HasFDerivAt
      (((Ω : Set ℂ).indicator w) ⋆[lsmul ℝ ℝ, volume] κ)
      ((InnerProductSpace.toDual ℝ ℂ)
        ((κ ⋆[lsmul ℝ ℝ, volume] ((Ω : Set ℂ).indicator G)) x)) x := by
  classical
  let w₀ : ℂ → ℝ := (Ω : Set ℂ).indicator w
  let G₀ : ℂ → ℂ := (Ω : Set ℂ).indicator G
  have hw₀ : Integrable w₀ volume := hw.integrable_indicator Ω.isOpen.measurableSet
  have hG₀ : Integrable G₀ volume := hG.integrable_indicator Ω.isOpen.measurableSet
  have hκdiff : Differentiable ℝ κ := hκsmooth.differentiable (by simp)
  let ψ : TestFunction Ω ℝ ⊤ :=
    ⟨fun y ↦ κ (x - y), hκsmooth.comp (contDiff_const.sub contDiff_id),
      (isCompact_closedBall x ε).of_isClosed_subset (isClosed_tsupport _)
        (weakGradientConvolution_reflect_support hκsupport x),
      (weakGradientConvolution_reflect_support hκsupport x).trans hclosed⟩
  have hpair (v : ℂ) :
      (∫ y in (Ω : Set ℂ), w y * fderiv ℝ κ (x - y) v) =
        ∫ y in (Ω : Set ℂ), inner ℝ (G y) v * κ (x - y) := by
    apply neg_inj.mp
    have h := hgrad v ψ
    change (∫ y in (Ω : Set ℂ), w y * fderiv ℝ (fun z ↦ κ (x - z)) y v) =
      -(∫ y in (Ω : Set ℂ), inner ℝ (G y) v * κ (x - y)) at h
    simpa only [weakGradientConvolution_fderiv_reflect hκdiff x, mul_neg, integral_neg] using h
  have hdiff := hκcompact.hasFDerivAt_convolution_right (lsmul ℝ ℝ)
    hw₀.locallyIntegrable (hκsmooth.of_le (by simp)) x
  refine hdiff.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  rw [convolution_precompR_apply (lsmul ℝ ℝ) hw₀.locallyIntegrable (hκcompact.fderiv ℝ)
    (hκsmooth.continuous_fderiv (by simp)) x v, InnerProductSpace.toDual_apply_apply]
  calc
    (w₀ ⋆[lsmul ℝ ℝ, volume] fun y ↦ fderiv ℝ κ y v) x =
        ∫ y in (Ω : Set ℂ), w y * fderiv ℝ κ (x - y) v := by
      rw [convolution_lsmul, ← integral_indicator Ω.isOpen.measurableSet]
      apply integral_congr_ae
      filter_upwards with y
      by_cases hy : y ∈ (Ω : Set ℂ) <;> simp [w₀, hy]
    _ = ∫ y in (Ω : Set ℂ), inner ℝ (G y) v * κ (x - y) := hpair v
    _ = ((fun y ↦ inner ℝ (G₀ y) v) ⋆[lsmul ℝ ℝ, volume] κ) x := by
      rw [convolution_lsmul, ← integral_indicator Ω.isOpen.measurableSet]
      apply integral_congr_ae
      filter_upwards with y
      by_cases hy : y ∈ (Ω : Set ℂ) <;> simp [G₀, hy]
    _ = (κ ⋆[lsmul ℝ ℝ, volume] fun y ↦ inner ℝ (G₀ y) v) x := by
      have hcomm : (fun y ↦ inner ℝ (G₀ y) v) ⋆ κ =
          κ ⋆ (fun y ↦ inner ℝ (G₀ y) v) :=
        convolution_symm (lsmul ℝ ℝ) (by ext; simp)
      exact congrFun hcomm x
    _ = inner ℝ ((κ ⋆[lsmul ℝ ℝ, volume] G₀) x) v :=
      (weakGradientConvolution_inner_convolution hG₀.locallyIntegrable hκcompact
        hκsmooth.continuous x v).symm

end CriticalPoint
