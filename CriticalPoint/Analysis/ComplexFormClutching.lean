module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Tactic

/-! The coefficient of the trace-free part of a real symmetric form relative to
a second symmetric form, and its rotation law in complex coordinates. -/

@[expose] public section
noncomputable section

namespace CriticalPoint

abbrev ComplexForm := ℂ →L[ℝ] ℂ →L[ℝ] ℝ

def ComplexForm.trace (H : ComplexForm) : ℝ :=
  H 1 1 + H Complex.I Complex.I

def ComplexForm.anisotropy (H : ComplexForm) : ℂ :=
  ⟨H 1 1 - H Complex.I Complex.I, 2 * H 1 Complex.I⟩

/-- The trace-free coefficient multiplied by the trace of the reference form. -/
def complexFormCoefficient (H K : ComplexForm) : ℂ :=
  K.anisotropy * (H.trace : ℂ) - H.anisotropy * (K.trace : ℂ)

private theorem form_apply (H : ComplexForm)
    (hH : ∀ v w, H v w = H w v) (v w : ℂ) :
    H v w = v.re * w.re * H 1 1 + (v.re * w.im + v.im * w.re) * H 1 Complex.I +
      v.im * w.im * H Complex.I Complex.I := by
  have hv (z : ℂ) : z.re • (1 : ℂ) + z.im • Complex.I = z := by
    apply Complex.ext <;> simp
  conv_lhs => rw [← hv v, ← hv w]
  simp only [map_add, map_smul, add_apply, smul_apply,
    smul_eq_mul, hH Complex.I 1]
  ring

/-- With positive reference trace, the coefficient vanishes exactly when the
two forms are proportional. -/
theorem complexFormCoefficient_eq_zero_iff (H K : ComplexForm)
    (hH : ∀ v w, H v w = H w v) (hK : ∀ v w, K v w = K w v)
    (htr : 0 < H 1 1 + H Complex.I Complex.I) :
    complexFormCoefficient H K = 0 ↔
      ∃ c : ℝ, ∀ v w, K v w = c * H v w := by
  constructor
  · intro h
    let c := K.trace / H.trace
    have hc : K.trace = c * H.trace := by
      dsimp [c]
      exact (div_mul_cancel₀ _ htr.ne').symm
    have hh : K.anisotropy = (c : ℂ) * H.anisotropy := by
      have hn : (H.trace : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htr.ne'
      apply mul_right_cancel₀ hn
      rw [complexFormCoefficient, sub_eq_zero] at h
      rw [h, hc, Complex.ofReal_mul]
      ring
    have hr := congrArg Complex.re hh
    have hi := congrArg Complex.im hh
    simp [ComplexForm.anisotropy, Complex.mul_re] at hr
    simp [ComplexForm.anisotropy, Complex.mul_im] at hi
    unfold ComplexForm.trace at hc
    have h₁₁ : K 1 1 = c * H 1 1 := by linear_combination (hc + hr) / 2
    have h₁ᵢ : K 1 Complex.I = c * H 1 Complex.I := by linear_combination hi / 2
    have hᵢᵢ : K Complex.I Complex.I = c * H Complex.I Complex.I := by
      linear_combination (hc - hr) / 2
    refine ⟨c, fun v w ↦ ?_⟩
    rw [form_apply K hK, form_apply H hH, h₁₁, h₁ᵢ, hᵢᵢ]
    ring
  · rintro ⟨c, hc⟩
    apply Complex.ext <;>
      simp [complexFormCoefficient, ComplexForm.trace, ComplexForm.anisotropy, hc, Complex.mul_re,
        Complex.mul_im] <;> ring

/-- Pullback of a form on the real plane by complex multiplication. -/
def complexFormPullback (d : ℂ) (H : ComplexForm) : ComplexForm :=
  H.bilinearComp (ContinuousLinearMap.mul ℝ ℂ d) (ContinuousLinearMap.mul ℝ ℂ d)

@[simp]
theorem complexFormPullback_apply (d : ℂ) (H : ComplexForm) (v w : ℂ) :
    complexFormPullback d H v w = H (d * v) (d * w) :=
  rfl

private theorem formTrace_pullback (H : ComplexForm)
    (hH : ∀ v w, H v w = H w v) (d : ℂ) (hd : ‖d‖ = 1) :
    (complexFormPullback d H).trace = H.trace := by
  have hn : d.re * d.re + d.im * d.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hd, one_pow]
  simp only [ComplexForm.trace, complexFormPullback_apply, mul_one]
  rw [form_apply H hH d d, form_apply H hH (d * Complex.I) (d * Complex.I)]
  simp only [
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    zero_sub]
  linear_combination (H 1 1 + H Complex.I Complex.I) * hn

private theorem formAnisotropy_pullback (H : ComplexForm)
    (hH : ∀ v w, H v w = H w v) (d : ℂ) :
    (complexFormPullback d H).anisotropy = (star d)^2 * H.anisotropy := by
  simp only [ComplexForm.anisotropy, complexFormPullback_apply, mul_one]
  rw [form_apply H hH d d, form_apply H hH (d * Complex.I) (d * Complex.I),
    form_apply H hH d (d * Complex.I)]
  apply Complex.ext <;>
    simp [pow_two, Complex.mul_re, Complex.mul_im] <;>
    ring

/-- Rotating both arguments of both forms by a unit complex number multiplies
the coefficient by the square of its conjugate. -/
theorem complexFormCoefficient_pullback (H K : ComplexForm)
    (hH : ∀ v w, H v w = H w v) (hK : ∀ v w, K v w = K w v)
    (d : ℂ) (hd : ‖d‖ = 1) :
    complexFormCoefficient (complexFormPullback d H) (complexFormPullback d K) =
      (star d)^2 * complexFormCoefficient H K := by
  rw [complexFormCoefficient, complexFormCoefficient, formTrace_pullback H hH d hd,
    formTrace_pullback K hK d hd, formAnisotropy_pullback H hH, formAnisotropy_pullback K hK]
  ring

end CriticalPoint
