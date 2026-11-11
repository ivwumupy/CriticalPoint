module

public import CriticalPoint.Analysis.HankelRadialMode
public import CriticalPoint.Analysis.AngularProductIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic

/-! The compact radial profiles in the proof of Gu–Yau, Proposition 7.6. -/

@[expose] public noncomputable section
open MeasureTheory Set Complex Real
open scoped Topology

namespace CriticalPoint

private theorem integral_cos_substitution (f : ℝ → ℂ) (hf : Continuous f) :
    (∫ ρ in (0 : ℝ)..2, f ρ) =
      ∫ t in (0 : ℝ)..Real.pi/2, ((2 * Real.sin t : ℝ) : ℂ) * f (2 * Real.cos t) := by
  have h := intervalIntegral.integral_deriv_smul_comp
    (a := (0 : ℝ)) (b := Real.pi / 2) (f := fun t : ℝ ↦ 2 * Real.cos t)
    (f' := fun t : ℝ ↦ -(2 * Real.sin t))
    (fun x _ ↦ by convert (Real.hasDerivAt_cos x).const_mul 2 using 1; ring)
    (by fun_prop) hf
  simp only [Real.cos_zero, mul_one, Real.cos_pi_div_two, mul_zero, Complex.real_smul,
    Function.comp_apply, Complex.ofReal_neg, neg_mul, intervalIntegral.integral_neg] at h
  rw [intervalIntegral.integral_symm 0 2] at h
  exact neg_injective h.symm

def angularWaveProfile (n : ℤ) (ρ : ℝ) : ℂ :=
  ((Real.sin (Real.arccos (ρ/2)) * Real.cos ((n : ℝ) * Real.arccos (ρ/2)) : ℝ) : ℂ)
def angularKernelProfile (l : ℤ) (ρ : ℝ) : ℂ :=
  ((ρ * Real.cos ((l : ℝ) * Real.arccos (ρ/2)) : ℝ) : ℂ)

private theorem angle_at_cos {t : ℝ} (ht : t ∈ uIcc (0 : ℝ) (Real.pi/2)) :
    Real.arccos (2 * Real.cos t / 2) = t := by
  rw [uIcc_of_le (by positivity)] at ht
  simp [Real.arccos_cos ht.1 (ht.2.trans (by linarith [Real.pi_pos]))]

private theorem profile_hankel (k : ℤ) (f : ℝ → ℂ) (hf : Continuous f) (r : ℝ) :
    hankelTransform k ((Ioc 0 2).indicator f) r =
      ∫ t in (0 : ℝ)..Real.pi/2, ((2 * Real.sin t : ℝ) : ℂ) *
        ((2 * Real.cos t : ℝ) : ℂ) * besselJ k (↑(r * (2 * Real.cos t))) * f (2 * Real.cos t) := by
  let q (ρ : ℝ) := (ρ : ℂ) * besselJ k (↑(r * ρ)) * f ρ
  have hJ : Continuous (besselJ (k : ℂ)) :=
    continuous_iff_continuousAt.mpr fun z ↦ (analyticAt_besselJ_int k z).continuousAt
  have hq : Continuous q := (Complex.continuous_ofReal.mul
    (hJ.comp (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))).mul hf
  rw [hankelTransform]
  have heq (ρ : ℝ) : (ρ : ℂ) * besselJ k (↑(r * ρ)) * ((Ioc (0 : ℝ) 2).indicator f ρ) =
      (Ioc (0 : ℝ) 2).indicator q ρ := by
    by_cases h : ρ ∈ Ioc (0 : ℝ) 2 <;> simp [h,q]
  simp_rw [heq]
  rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr (show Ioc (0 : ℝ) 2 ⊆ Ioi 0 from fun _ h ↦ h.1),
    ← intervalIntegral.integral_of_le (by norm_num), integral_cos_substitution q hq]
  congr 1
  funext t
  dsimp [q]
  ring

/-- The kernel (7.4) is the order `m+j-3` Hankel transform of a radial profile
supported in `(0,2]`. -/
theorem hankelTransform_angularKernel (m j : ℤ) (r : ℝ) :
    hankelTransform (m+j-3) ((Ioc (0 : ℝ) 2).indicator
      (fun ρ ↦ ((ρ * Real.cos (((m-j : ℤ) : ℝ) * Real.arccos (ρ/2)) : ℝ) : ℂ))) r =
      8 * ∫ t in (0 : ℝ)..Real.pi/2,
        besselJ ((m+j-3 : ℤ) : ℂ) (↑(2*r*Real.cos t)) *
          ((Real.sin t * Real.cos t ^ 2 * Real.cos (((m-j : ℤ) : ℝ)*t) : ℝ) : ℂ) := by
  change hankelTransform _ ((Ioc 0 2).indicator (angularKernelProfile (m-j))) r = _
  have hc : Continuous (angularKernelProfile (m-j)) := by unfold angularKernelProfile; fun_prop
  rw [profile_hankel _ _ hc,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  simp only [angularKernelProfile, angle_at_cos ht, show r*(2*Real.cos t) = 2*r*Real.cos t by ring]
  push_cast
  ring

/-- The profile associated to a single ordered pair in the energy expansion. -/
theorem hankelTransform_angularWave (k n : ℤ) (r : ℝ) :
    hankelTransform k ((Ioc (0 : ℝ) 2).indicator (angularWaveProfile n)) r =
      4 * ∫ t in (0 : ℝ)..Real.pi/2, besselJ k (↑(2*r*Real.cos t)) *
        ((Real.sin t ^ 2 * Real.cos t * Real.cos ((n : ℝ)*t) : ℝ) : ℂ) := by
  have hc : Continuous (angularWaveProfile n) := by unfold angularWaveProfile; fun_prop
  rw [profile_hankel _ _ hc, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  simp only [angularWaveProfile, angle_at_cos ht, show r*(2*Real.cos t) = 2*r*Real.cos t by ring]
  push_cast
  ring

/-- The radial input pairing in (A.10) is precisely twice the angular integral of (7.3). -/
theorem integral_angularProfile_pair (n l : ℤ) :
    (∫ ρ in (0 : ℝ)..2, (ρ : ℂ) * angularWaveProfile n ρ * angularKernelProfile l ρ) =
      2 * ∫ t in (0 : ℝ)..Real.pi/2,
        ((Real.sin (2*t)^2 * Real.cos ((n : ℝ)*t) * Real.cos ((l : ℝ)*t) : ℝ) : ℂ) := by
  have hc : Continuous (fun ρ : ℝ ↦ (ρ : ℂ) * angularWaveProfile n ρ * angularKernelProfile l ρ) :=
    by unfold angularWaveProfile angularKernelProfile; fun_prop
  rw [integral_cos_substitution _ hc, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  simp only [angularWaveProfile, angularKernelProfile, angle_at_cos ht, Real.sin_two_mul]
  push_cast
  ring

end CriticalPoint
