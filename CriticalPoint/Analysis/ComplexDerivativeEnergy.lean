module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Compact complex derivative energy

For an actual complex inner-product space `F`, a compactly supported C2 map
`f : ℂ → F` satisfies the exact identity
`∫ ‖Df(1) + I • Df(I)‖² = ∫ (‖Df(1)‖² + ‖Df(I)‖²)` for the original Lebesgue
volume on the complex plane. The real normed-space structure and scalar tower
are explicit and are used unchanged by all derivatives. No completeness or
finite-dimensionality assumption on `F` is needed.

The native real-bilinear complex inner product, composed with complex
multiplication by `I` and its real-part functional, gives the mixed energy
pairing. Compact support and C2 regularity make all scalar integrands through
second derivatives continuous and integrable. Native directional integration
by parts, applied in both orders, and the actual symmetric second Frechet
derivative equate the two mixed integrals. Multiplication by `I` is skew for
the real part of the original complex inner product, so that common integral
is its own negative and vanishes. Expanding the actual norm square and using
integrability then proves the identity. No cancellation, energy, or integration
by parts law is supplied as a hypothesis, and no target norm, scalar structure,
or measure is replaced.

This is the standard compact-support Wirtinger/Jacobian energy cancellation.
It supplies the vector-valued base estimate for the planar dbar Carleman
argument, including the actual two-component complex system used in local
unique continuation and the geometric elliptic analysis for Gu–Yau,
`critical-points.pdf`, Theorem 1.2. The proof uses Mathlib's native bilinear
integration by parts and C2 Hessian-symmetry theorems.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology RealInnerProductSpace

noncomputable section
namespace CriticalPoint

section RealBilinear
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem compact_bilinear_integrable (B : F →L[ℝ] F →L[ℝ] ℝ)
    {g h : ℂ → F} (hg : Continuous g) (hh : Continuous h)
    (hgc : HasCompactSupport g) (hhc : HasCompactSupport h) :
    Integrable (fun z ↦ B (g z) (h z)) (volume : Measure ℂ) := by
  have hs : HasCompactSupport (fun z : ℂ ↦ B (g z) (h z)) :=
    hgc.comp₂_left (m := fun a b : F ↦ B a b) hhc (by simp)
  exact ((B.continuous.comp hg).clm_apply hh).integrable_of_hasCompactSupport hs

private theorem integral_mixed_bilinear (B : F →L[ℝ] F →L[ℝ] ℝ)
    {f : ℂ → F} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) (v w : ℂ) :
    (∫ z, B (fderiv ℝ f z v) (fderiv ℝ f z w)) =
      ∫ z, B (fderiv ℝ f z w) (fderiv ℝ f z v) := by
  let d : ℂ → ℂ → F := fun u z ↦ fderiv ℝ f z u
  have hd (u : ℂ) : ContDiff ℝ 1 (d u) :=
    (hf.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hdc (u : ℂ) : HasCompactSupport (d u) := hfc.fderiv_apply ℝ u
  have hdd (u t : ℂ) : Continuous (fun z ↦ fderiv ℝ (d u) z t) :=
    ((hd u).continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hddc (u t : ℂ) : HasCompactSupport (fun z ↦ fderiv ℝ (d u) z t) :=
    (hdc u).fderiv_apply ℝ t
  have hm (z : ℂ) : fderiv ℝ (d w) z v = fderiv ℝ (d v) z w := by
    have hfd : DifferentiableAt ℝ (fderiv ℝ f) z :=
      (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) z
    have hs := (hf.contDiffAt (x := z)).isSymmSndFDerivAt (by norm_num)
    dsimp only [d]
    rw [fderiv_clm_apply hfd (differentiableAt_const _),
      fderiv_clm_apply hfd (differentiableAt_const _)]
    simpa using hs.eq v w
  have h₁ := integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (μ := (volume : Measure ℂ)) (B := B) (f := f) (g := d w) (v := v)
    (compact_bilinear_integrable B (hd v).continuous (hd w).continuous (hdc v) (hdc w))
    (compact_bilinear_integrable B hf.continuous (hdd w v) hfc (hddc w v))
    (compact_bilinear_integrable B hf.continuous (hd w).continuous hfc (hdc w))
    (fun z _ ↦ hf.differentiable (by norm_num) z)
    (fun z _ ↦ (hd w).differentiable (by norm_num) z)
  have h₂ := integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (μ := (volume : Measure ℂ)) (B := B) (f := f) (g := d v) (v := w)
    (compact_bilinear_integrable B (hd w).continuous (hd v).continuous (hdc w) (hdc v))
    (compact_bilinear_integrable B hf.continuous (hdd v w) hfc (hddc v w))
    (compact_bilinear_integrable B hf.continuous (hd v).continuous hfc (hdc v))
    (fun z _ ↦ hf.differentiable (by norm_num) z)
    (fun z _ ↦ (hd v).differentiable (by norm_num) z)
  have he : (∫ z, B (f z) (fderiv ℝ (d w) z v)) =
      ∫ z, B (f z) (fderiv ℝ (d v) z w) := by
    apply integral_congr_ae
    exact ae_of_all _ fun z ↦ congrArg (B (f z)) (hm z)
  have hn := h₁.symm.trans (he.trans h₂)
  exact neg_injective hn
end RealBilinear

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]

omit [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] in
private theorem real_inner_I_skew (a b : F) :
    (inner ℂ a (Complex.I • b)).re = -(inner ℂ b (Complex.I • a)).re := by
  simp only [inner_smul_right, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul,
    one_mul, zero_sub]
  exact congrArg Neg.neg (inner_im_symm (𝕜 := ℂ) a b)

/-- The exact compactly supported complex first-order energy identity on the
original complex plane with Lebesgue volume. The supplied compatible real
scalar structure is retained, and only C2 regularity is required. -/
theorem integral_dbar_energy {f : ℂ → F} (hf : ContDiff ℝ 2 f)
    (hfc : HasCompactSupport f) :
    (∫ z, ‖fderiv ℝ f z 1 + Complex.I • fderiv ℝ f z Complex.I‖ ^ 2) =
      ∫ z, ‖fderiv ℝ f z 1‖ ^ 2 + ‖fderiv ℝ f z Complex.I‖ ^ 2 := by
  let d : ℂ → ℂ → F := fun u z ↦ fderiv ℝ f z u
  have hd (u : ℂ) : Continuous (d u) :=
    (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hdc (u : ℂ) : HasCompactSupport (d u) := hfc.fderiv_apply ℝ u
  let J : F →L[ℝ] F := ContinuousLinearMap.lsmul ℝ ℂ Complex.I
  let C : F →L[ℝ] F →L[ℝ] ℂ :=
    (isBoundedBilinearMap_inner (𝕜 := ℂ) (E := F)).toContinuousLinearMap
  let B : F →L[ℝ] F →L[ℝ] ℝ :=
    (Complex.reCLM.postcomp F).comp (C.bilinearComp (ContinuousLinearMap.id ℝ F) J)
  have hB (a b : F) : B a b = (inner ℂ a (Complex.I • b)).re := rfl
  have hcross : (∫ z, (inner ℂ (d 1 z) (Complex.I • d Complex.I z)).re) = 0 := by
    have he := integral_mixed_bilinear B hf hfc 1 Complex.I
    simp only [hB] at he
    have hs : (∫ z, (inner ℂ (d Complex.I z) (Complex.I • d 1 z)).re) =
        -(∫ z, (inner ℂ (d 1 z) (Complex.I • d Complex.I z)).re) := by
      rw [← integral_neg]
      apply integral_congr_ae
      exact ae_of_all _ fun z ↦ by
        exact real_inner_I_skew _ _
    change (∫ z, (inner ℂ (d 1 z) (Complex.I • d Complex.I z)).re) =
      ∫ z, (inner ℂ (d Complex.I z) (Complex.I • d 1 z)).re at he
    linarith
  have hnorm (u : ℂ) : Integrable (fun z ↦ ‖d u z‖ ^ 2) := by
    have hcont : Continuous (fun z ↦ ‖d u z‖ ^ 2) := (hd u).norm.pow 2
    have hs : HasCompactSupport (fun z ↦ ‖d u z‖ ^ 2) := by
      simpa only [Function.comp_def] using
        (hdc u).comp_left (g := fun a : F ↦ ‖a‖ ^ 2) (by simp)
    exact hcont.integrable_of_hasCompactSupport hs
  have hcrossInt : Integrable (fun z ↦ (inner ℂ (d 1 z) (Complex.I • d Complex.I z)).re) :=
    compact_bilinear_integrable B (hd 1) (hd Complex.I) (hdc 1) (hdc Complex.I)
  have hpoint (z : ℂ) : ‖d 1 z + Complex.I • d Complex.I z‖ ^ 2 =
      (‖d 1 z‖ ^ 2 + ‖d Complex.I z‖ ^ 2) +
        2 * (inner ℂ (d 1 z) (Complex.I • d Complex.I z)).re := by
    rw [norm_add_sq (𝕜 := ℂ), norm_smul, Complex.norm_I, one_mul]
    change ‖d 1 z‖ ^ 2 + 2 * (inner ℂ (d 1 z) (Complex.I • d Complex.I z)).re +
      ‖d Complex.I z‖ ^ 2 = _
    ring
  calc
    _ = ∫ z, (‖d 1 z‖ ^ 2 + ‖d Complex.I z‖ ^ 2) +
        2 * (inner ℂ (d 1 z) (Complex.I • d Complex.I z)).re := by
      apply integral_congr_ae
      exact ae_of_all _ hpoint
    _ = (∫ z, ‖d 1 z‖ ^ 2 + ‖d Complex.I z‖ ^ 2) +
        2 * (∫ z, (inner ℂ (d 1 z) (Complex.I • d Complex.I z)).re) := by
      rw [← integral_const_mul]
      exact integral_add ((hnorm 1).add (hnorm Complex.I)) (hcrossInt.const_mul 2)
    _ = _ := by rw [hcross, mul_zero, add_zero]

end CriticalPoint
