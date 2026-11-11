module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Ring

/-!
# Quantization for a periodic absolutely continuous rotation

This is the one-dimensional analytic core of Gu–Yau, Theorem 5.3, pp. 17–18.
The coefficient `q` is only interval-integrable and the two components are
only absolutely continuous. Their differential identities are assumed almost
everywhere, not pointwise. A unit initial vector and matching endpoint values
force the integral of `q` to be an integer multiple of `2 * pi`.

Rotate the vector by the primitive of `q`. The primitive is absolutely
continuous, as are its sine and cosine by Lipschitz composition. Both rotated
components are therefore absolutely continuous with zero derivative almost
everywhere, hence constant by
`AbsolutelyContinuousOnInterval.const_of_ae_hasDerivAt_zero`. The endpoint
condition makes the resulting rotation fix the initial unit vector; its cosine
is one, and `Real.cos_eq_one_iff` gives the integer quantization.

For the circular flux argument, `q(t) = 2 * r * partial_nu(w)(gamma(t))`.
Sobolev slicing and the first-order surface equations remain separate
prerequisites. No surface regularity, smooth coefficient, global angular lift,
or flux assumption is hidden here. The theorem permits either interval
orientation and requires the norm identity only at the initial endpoint.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

open MeasureTheory Set

namespace CriticalPoint

/-- A closed absolutely continuous solution of the planar rotation ODE has
an integral angular velocity in `2 * pi * Z`. Only its initial norm is used. -/
theorem periodic_rotation_integral_quantized
    {a b q : ℝ → ℝ} {T : ℝ}
    (ha : AbsolutelyContinuousOnInterval a 0 T)
    (hb : AbsolutelyContinuousOnInterval b 0 T)
    (hq : IntervalIntegrable q volume 0 T)
    (haT : a T = a 0) (hbT : b T = b 0)
    (hunit : a 0 ^ 2 + b 0 ^ 2 = 1)
    (hode : ∀ᵐ t, t ∈ uIcc 0 T →
      HasDerivAt a (q t * b t) t ∧ HasDerivAt b (-(q t * a t)) t) :
    ∃ k : ℤ, (∫ t in 0..T, q t) = (k : ℝ) * (2 * Real.pi) := by
  let F : ℝ → ℝ := fun t ↦ ∫ s in 0..t, q s
  have hF : AbsolutelyContinuousOnInterval F 0 T :=
    hq.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have hFd : ∀ᵐ t, t ∈ uIcc 0 T → HasDerivAt F (q t) t := by
    filter_upwards [hq.ae_hasDerivAt_integral] with t ht hmem
    exact ht hmem 0 (by simp)
  have hcos : AbsolutelyContinuousOnInterval (fun t ↦ Real.cos (F t)) 0 T := by
    simpa only [Function.comp_def] using
      Real.lipschitzWith_cos.comp_absolutelyContinuousOnInterval hF
  have hsin : AbsolutelyContinuousOnInterval (fun t ↦ Real.sin (F t)) 0 T := by
    simpa only [Function.comp_def] using
      Real.lipschitzWith_sin.comp_absolutelyContinuousOnInterval hF
  let C : ℝ → ℝ := fun t ↦ Real.cos (F t) * a t - Real.sin (F t) * b t
  let S : ℝ → ℝ := fun t ↦ Real.sin (F t) * a t + Real.cos (F t) * b t
  have hC : AbsolutelyContinuousOnInterval C 0 T :=
    (hcos.fun_mul ha).fun_sub (hsin.fun_mul hb)
  have hS : AbsolutelyContinuousOnInterval S 0 T :=
    (hsin.fun_mul ha).fun_add (hcos.fun_mul hb)
  have hCd : ∀ᵐ t, t ∈ uIcc 0 T → HasDerivAt C 0 t := by
    filter_upwards [hFd, hode] with t hFt ht hmem
    have hd := ((hFt hmem).cos.mul (ht hmem).1).sub
      ((hFt hmem).sin.mul (ht hmem).2)
    convert hd using 1
    ring
  have hSd : ∀ᵐ t, t ∈ uIcc 0 T → HasDerivAt S 0 t := by
    filter_upwards [hFd, hode] with t hFt ht hmem
    have hd := ((hFt hmem).sin.mul (ht hmem).1).add
      ((hFt hmem).cos.mul (ht hmem).2)
    convert hd using 1
    ring
  obtain ⟨c, hc⟩ := hC.const_of_ae_hasDerivAt_zero hCd
  obtain ⟨s, hs⟩ := hS.const_of_ae_hasDerivAt_zero hSd
  have hCend : Real.cos (F T) * a 0 - Real.sin (F T) * b 0 = a 0 := by
    have h := (hc T (by simp)).trans (hc 0 (by simp)).symm
    simpa [C, F, haT, hbT] using h
  have hSend : Real.sin (F T) * a 0 + Real.cos (F T) * b 0 = b 0 := by
    have h := (hs T (by simp)).trans (hs 0 (by simp)).symm
    simpa [S, F, haT, hbT] using h
  have hdot : Real.cos (F T) * (a 0 ^ 2 + b 0 ^ 2) = a 0 ^ 2 + b 0 ^ 2 := by
    calc
      _ = (Real.cos (F T) * a 0 - Real.sin (F T) * b 0) * a 0 +
          (Real.sin (F T) * a 0 + Real.cos (F T) * b 0) * b 0 := by ring
      _ = _ := by rw [hCend, hSend]; ring
  have hcos_one : Real.cos (F T) = 1 := by simpa only [hunit, mul_one] using hdot
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff (F T)).mp hcos_one
  exact ⟨k, hk.symm⟩

end CriticalPoint
