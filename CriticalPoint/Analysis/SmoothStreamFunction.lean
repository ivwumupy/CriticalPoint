module

public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.Analysis.Complex.RealDeriv

/-!
# Smooth stream functions of divergence-free planar fluxes

A smooth vector field `H : ℂ → ℂ` on an open convex set, with vanishing
Cartesian divergence, admits a smooth stream function `v` satisfying
`v_x = -Im H` and `v_y = Re H`. These hypotheses concern the actual
Fréchet derivative of the supplied field.

This is the harmonic-conjugate step in the construction of local isothermal
coordinates in Section 5 of the source paper. The scalar elliptic existence
problem remains a separate prerequisite. The proof identifies the rotated flux
with a closed real one-form and applies Mathlib's Poincaré lemma on a convex
set. Its primitive is smooth because its derivative is the original smooth
one-form.
-/

@[expose] public noncomputable section

open Set Complex
open scoped Topology ContDiff

namespace CriticalPoint

private def rotatedFluxL : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) :=
  (ContinuousLinearMap.toSpanSingleton ℝ imCLM).comp reCLM -
    (ContinuousLinearMap.toSpanSingleton ℝ reCLM).comp imCLM

private theorem rotatedFluxL_apply (h v : ℂ) :
    rotatedFluxL h v = h.re * v.im - h.im * v.re := by
  rfl

private theorem complex_linear_expansion (L : ℂ →L[ℝ] ℂ) (z : ℂ) :
    L z = z.re • L 1 + z.im • L I := by
  conv_lhs => rw [← Complex.re_add_im z]
  rw [map_add]
  congr 1
  · simpa using L.map_smul z.re (1 : ℂ)
  · simpa [Complex.real_smul] using L.map_smul z.im I

private theorem rotatedFluxL_derivative_symm (L : ℂ →L[ℝ] ℂ)
    (hdiv : (L 1).re + (L I).im = 0) (u v : ℂ) :
    rotatedFluxL (L u) v = rotatedFluxL (L v) u := by
  rw [rotatedFluxL_apply, rotatedFluxL_apply, complex_linear_expansion L u,
    complex_linear_expansion L v]
  simp only [add_re, add_im, real_smul, mul_re, mul_im, ofReal_re, ofReal_im,
    zero_mul, sub_zero]
  linear_combination (u.re * v.im - v.re * u.im) * hdiv

/-- A smooth divergence-free flux has a smooth stream function on an open convex domain. -/
theorem exists_smooth_stream_function {U : Set ℂ} (hU : IsOpen U) (hconv : Convex ℝ U)
    {H : ℂ → ℂ} (hH : ContDiffOn ℝ ∞ H U)
    (hdiv : ∀ z ∈ U, (fderiv ℝ H z 1).re + (fderiv ℝ H z I).im = 0) :
    ∃ v : ℂ → ℝ, ContDiffOn ℝ ∞ v U ∧
      ∀ z ∈ U, fderiv ℝ v z 1 = -(H z).im ∧ fderiv ℝ v z I = (H z).re := by
  let η : ℂ → ℂ →L[ℝ] ℝ := fun z ↦ rotatedFluxL (H z)
  have hη : ContDiffOn ℝ ∞ η U := rotatedFluxL.contDiff.comp_contDiffOn hH
  have hs : ∀ z ∈ U, ∀ a b, fderiv ℝ η z a b = fderiv ℝ η z b a := by
    intro z hz a b
    have hdH := (hH z hz).contDiffAt (hU.mem_nhds hz) |>.differentiableAt (by simp)
    have hD : fderiv ℝ η z = rotatedFluxL.comp (fderiv ℝ H z) :=
      (rotatedFluxL.hasFDerivAt.comp z hdH.hasFDerivAt).fderiv
    rw [hD]
    exact rotatedFluxL_derivative_symm (fderiv ℝ H z) (hdiv z hz) a b
  obtain ⟨v, hv⟩ := hconv.exists_forall_hasFDerivAt_of_fderiv_symmetric hU
    (hη.differentiableOn (by simp)) hs
  refine ⟨v, ?_, ?_⟩
  · apply (contDiffOn_infty_iff_fderiv_of_isOpen hU).mpr
    refine ⟨fun z hz ↦ (hv z hz).differentiableAt.differentiableWithinAt, ?_⟩
    apply hη.congr
    exact fun z hz ↦ (hv z hz).fderiv
  · intro z hz
    rw [(hv z hz).fderiv]
    simp only [η, rotatedFluxL_apply, one_im, one_re, I_im, I_re, mul_zero,
      zero_sub, mul_one, sub_zero, and_self]

end CriticalPoint
