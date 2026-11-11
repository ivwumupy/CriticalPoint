module

public import CriticalPoint.Analysis.HankelRadialMode
import CriticalPoint.Analysis.HankelAngularKernel
public import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Tactic

/-! The Fourier integral restricted to a single angular mode in Lemma A.5. -/

public noncomputable section
open Complex Set MeasureTheory Real
open scoped FourierTransform Real Topology

namespace CriticalPoint

private theorem integrable_polar_complex {F : ℂ → ℂ} (hF : Integrable F) :
    IntegrableOn (fun p : ℝ × ℝ ↦ p.1 • F (Complex.polarCoord.symm p))
      polarCoord.target volume := by
  let G := F ∘ Complex.measurableEquivRealProd.symm
  have hG : Integrable G volume :=
    (Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding).mpr hF
  have hIm : IntegrableOn G (polarCoord.symm '' polarCoord.target) volume := by
    rw [polarCoord.symm_image_target_eq_source]
    exact hG.integrableOn
  have hi := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    polarCoord.open_target.measurableSet
    (fun p _ ↦ (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt)
    polarCoord.symm.injOn G).mp hIm
  refine hi.congr_fun (fun p hp ↦ ?_) polarCoord.open_target.measurableSet
  simp only [det_fderivPolarCoordSymm, abs_of_pos hp.1, G,
    Function.comp_def, Complex.measurableEquivRealProd_symm_polarCoord_symm_apply]

private theorem polar_inner (r t : ℝ) (w : ℂ) :
    inner ℝ (Complex.polarCoord.symm (r,t)) w = r * ‖w‖ * Real.cos (t - w.arg) := by
  rw [Complex.inner, Complex.polarCoord_symm_apply, Real.cos_sub]
  simp only [mul_re, conj_re, conj_im, add_re, add_im, mul_im, ofReal_re, ofReal_im,
    zero_mul, mul_zero, sub_zero, add_zero, zero_add, I_re, I_im, mul_one]
  rw [← Complex.norm_mul_cos_arg w, ← Complex.norm_mul_sin_arg w]
  ring

private theorem fourier_radialLift_of_angular (k : ℤ) (f : ℝ → ℂ) (hf : Integrable (radialLift k f))
    (w : ℂ)
    (hk : ∀ a : ℝ, (∫ t in Ioo (-π) π, Complex.exp (↑(-a * Real.cos (t - w.arg)) * I) *
        Complex.exp (↑((k : ℝ) * t) * I)) =
      (2 * π : ℂ) * (-I) ^ k * Complex.exp (↑((k : ℝ) * w.arg) * I) * besselJ k a) :
    𝓕 (radialLift k f) w =
      (2 * π : ℂ) * (-I) ^ k * Complex.exp (↑((k : ℝ) * w.arg) * I) *
        hankelTransform k f (2 * π * ‖w‖) := by
  let F (z : ℂ) := Complex.exp (↑(-2 * π * inner ℝ z w) * I) * radialLift k f z
  have hFi : Integrable F := by
    have h := (Real.fourierIntegral_convergent_iff w).mpr hf
    simpa only [F, Circle.smul_def, Real.fourierChar_apply, mul_neg, neg_mul, smul_eq_mul] using h
  have hpolar := integrable_polar_complex hFi
  rw [polarCoord_target, Measure.volume_eq_prod] at hpolar
  let c := (2 * π : ℂ) * (-I) ^ k * Complex.exp (↑((k : ℝ) * w.arg) * I)
  rw [Real.fourier_eq']
  change (∫ z, F z) = c * _
  rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod,
    setIntegral_prod _ hpolar, hankelTransform, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  let a := 2 * π * ‖w‖ * r
  calc
    _ = ∫ t in Ioo (-π) π, ((r : ℂ) * f r) *
        (Complex.exp (↑(-a * Real.cos (t - w.arg)) * I) *
          Complex.exp (↑((k : ℝ) * t) * I)) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      have hp := Complex.polarCoord.right_inv
        (show (r,t) ∈ Complex.polarCoord.target from ⟨hr, ht⟩)
      rw [Complex.polarCoord_apply] at hp
      obtain ⟨hn, harg⟩ := Prod.mk.inj hp
      simp only [F, radialLift, polar_inner, Complex.real_smul, hn, harg]
      rw [show -2 * π * (r * ‖w‖ * Real.cos (t - w.arg)) =
        -a * Real.cos (t - w.arg) by dsimp [a]; ring]
      ring
    _ = _ := by rw [integral_const_mul, hk]; dsimp [c, a]; ring

/-- In angular mode `k`, the planar Fourier transform is the Hankel transform
evaluated at `2π‖w‖`, with its angular character and phase. -/
theorem fourier_radialLift (k : ℤ) (f : ℝ → ℂ) (hf : Integrable (radialLift k f))
    (w : ℂ) :
    𝓕 (radialLift k f) w =
      (2 * π : ℂ) * (-I) ^ k * Complex.exp (↑((k : ℝ) * w.arg) * I) *
        hankelTransform k f (2 * π * ‖w‖) := by
  apply fourier_radialLift_of_angular k f hf w
  intro a
  simpa only [ofReal_mul, ofReal_neg, ofReal_intCast, neg_mul, mul_neg, mul_assoc, mul_left_comm,
    mul_comm] using integral_hankel_angular_kernel k a w.arg

end CriticalPoint
