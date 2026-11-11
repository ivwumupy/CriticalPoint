module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! The endpoint Fresnel integral in the fixed-order Bessel expansion (A.7). -/

public section
open Complex MeasureTheory Set Filter Real
open scoped Topology
namespace CriticalPoint

private noncomputable def fresnelKernel (z : ℂ) : ℂ := cexp (-I * z ^ 2 / 2)
private noncomputable def turn (t : ℂ) := cexp (-I * t)

private theorem arc_norm {R t : ℝ} (hR : 0 < R) (ht : t ∈ Icc 0 (π/4)) :
    ‖fresnelKernel (R * turn t) * (R * turn t * -I)‖ ≤
      R * Real.exp ((-(2 * R ^ 2 / π)) * t) := by
  have hunit : ‖turn t‖ = 1 := by simp [turn, Complex.norm_exp]
  have hturn : (turn (t : ℂ)) ^ 2 = cexp ((-(2*t) : ℝ) * I) := by
    rw [turn, pow_two, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hnorm : ‖fresnelKernel (R * turn t)‖ = Real.exp (-R^2 * Real.sin (2*t)/2) := by
    rw [fresnelKernel, Complex.norm_exp, mul_pow, hturn]
    congr 1
    rw [← Complex.ofReal_pow, Complex.exp_mul_I]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im,
      Real.sin_neg, Real.cos_neg]
    ring
  rw [norm_mul, hnorm, norm_mul, norm_mul, hunit, norm_neg, Complex.norm_I,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, mul_one, mul_one, mul_comm]
  apply mul_le_mul_of_nonneg_left _ hR.le
  apply Real.exp_le_exp.mpr
  have h := Real.mul_le_sin (x := 2*t) (by linarith [ht.1]) (by linarith [ht.2])
  have H := mul_le_mul_of_nonneg_left h (sq_nonneg R)
  ring_nf at H ⊢
  linarith

private theorem arc_bound {R : ℝ} (hR : 0 < R) :
    ‖∫ t in (0:ℝ)..(π/4), fresnelKernel (R * turn t) * (R * turn t * -I)‖ ≤ π / (2*R) := by
  let a := -(2 * R ^ 2 / π)
  have ha : a < 0 := neg_lt_zero.mpr (by positivity)
  have hint := intervalIntegral.integral_comp_mul_left (f := Real.exp)
    (a := (0:ℝ)) (b := π/4) ha.ne
  rw [mul_zero, integral_exp] at hint
  calc
    _ ≤ ∫ t in (0:ℝ)..(π/4), ‖fresnelKernel (R * turn t) * (R * turn t * -I)‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by positivity)
    _ ≤ ∫ t in (0:ℝ)..(π/4), R * Real.exp (a * t) := by
      apply intervalIntegral.integral_mono_on (by positivity)
        (Continuous.intervalIntegrable (by unfold fresnelKernel turn; fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) (fun t ht ↦ arc_norm hR ht)
    _ = R * (a⁻¹ * (Real.exp (a * (π/4)) - 1)) := by
      rw [intervalIntegral.integral_const_mul, hint, Real.exp_zero, smul_eq_mul]
    _ ≤ R * (-a⁻¹) := by
      apply mul_le_mul_of_nonneg_left _ hR.le
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr ha.le)
        (Real.exp_pos (a * (π/4))).le]
    _ = _ := by dsimp [a]; field_simp

private theorem radial_integral_eq {F : ℂ → ℂ}
    (hd : ∀ z, HasDerivAt F (fresnelKernel z) z) (w : ℂ) (R : ℝ) :
    (∫ s in (0 : ℝ)..R, fresnelKernel (s * w) * w) = F (R * w) - F 0 := by
  have h (s : ℝ) : HasDerivAt (fun x : ℝ ↦ F (x * w)) (fresnelKernel (s * w) * w) s := by
    exact (show HasDerivAt (fun z : ℂ ↦ F (z * w)) _ (s : ℂ) by
      simpa only [Function.comp_def, id_eq, one_mul] using
        (hd (s * w)).comp (s : ℂ) ((hasDerivAt_id _).mul_const w)).comp_ofReal
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ h x)
    (Continuous.intervalIntegrable (by unfold fresnelKernel; fun_prop) 0 R)

private theorem arc_integral_eq {F : ℂ → ℂ}
    (hd : ∀ z, HasDerivAt F (fresnelKernel z) z) (R : ℝ) :
    (∫ t in (0 : ℝ)..(π / 4), fresnelKernel (R * turn t) * (R * turn t * -I)) =
      F (R * turn (π / 4 : ℝ)) - F R := by
  have h (t : ℝ) : HasDerivAt (fun s : ℝ ↦ F (R * turn s))
      (fresnelKernel (R * turn t) * (R * turn t * -I)) t := by
    have H : HasDerivAt turn (turn t * -I) (t : ℂ) := by
      unfold turn
      simpa only [id_eq, mul_one] using ((hasDerivAt_id (t : ℂ)).const_mul (-I)).cexp
    simpa only [Function.comp_def, mul_assoc] using
      ((hd (R * turn t)).comp (t : ℂ) (H.const_mul (R : ℂ))).comp_ofReal
  simpa [turn] using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ h x)
    (Continuous.intervalIntegrable (by unfold fresnelKernel turn; fun_prop) 0 (π/4))

private theorem rotated_kernel (x : ℝ) :
    fresnelKernel (x * turn (π/4 : ℝ)) = (Real.exp (-x^2 / 2) : ℂ) := by
  have hw : turn (π/4 : ℝ)^2 = -I := by
    unfold turn
    rw [pow_two, ← Complex.exp_add, show -I * (↑(π/4 : ℝ)) + -I * ↑(π/4 : ℝ) =
      -↑π/2*I by push_cast; ring, Complex.exp_neg_pi_div_two_mul_I]
  rw [Complex.ofReal_exp, fresnelKernel, mul_pow, hw]
  congr 1
  push_cast
  linear_combination (x : ℂ)^2 / 2 * I_sq

/-- Rotating the truncated Fresnel integral to the Gaussian ray incurs an
error at most π/(2R). -/
theorem fresnel_rotation_bound {R : ℝ} (hR : 0 < R) :
    ‖(∫ s : ℝ in 0..R, cexp (-I * s^2 / 2)) -
      (∫ s : ℝ in 0..R, (Real.exp (-s^2 / 2) : ℂ)) * cexp (-I * (π/4 : ℝ))‖ ≤ π / (2*R) := by
  have hg : Differentiable ℂ fresnelKernel := by unfold fresnelKernel; fun_prop
  obtain ⟨F, hF⟩ := hg.isExactOn_univ
  have hd (z : ℂ) := hF z (mem_univ z)
  have h₁ := radial_integral_eq hd 1 R
  simp only [mul_one] at h₁
  have h₂ := radial_integral_eq hd (turn (π/4 : ℝ)) R
  simp_rw [rotated_kernel] at h₂
  rw [intervalIntegral.integral_mul_const] at h₂
  change ‖(∫ s : ℝ in 0..R, fresnelKernel s) - _ * turn (π / 4 : ℝ)‖ ≤ _
  rw [h₁, h₂, sub_sub_sub_cancel_right, norm_sub_rev, ← arc_integral_eq hd]
  exact arc_bound hR

/-- The Fresnel integral as a limit of finite intervals. -/
theorem tendsto_fresnel_integral :
    Tendsto (fun R : ℝ ↦ ∫ s : ℝ in 0..R, cexp (-I * s^2 / 2)) atTop
      (𝓝 ((√(π/2) : ℂ) * cexp (-I * (π/4 : ℝ)))) := by
  let w := cexp (-I * (π/4 : ℝ))
  have hgi := integrable_exp_neg_mul_sq (b := (1/2 : ℝ)) (by norm_num)
  have hg := intervalIntegral_tendsto_integral_Ioi 0 hgi.integrableOn tendsto_id
  have hi : (∫ x : ℝ in Ioi 0, Real.exp (-(1/2:ℝ)*x^2)) = √(π/2) := by
    rw [integral_gaussian_Ioi]
    have ha := Real.sq_sqrt (show 0 ≤ π/(1/2:ℝ) by positivity)
    have hb := Real.sq_sqrt (show 0 ≤ π/2 by positivity)
    nlinarith [Real.sqrt_nonneg (π / (1/2:ℝ)), Real.sqrt_nonneg (π/2)]
  rw [hi] at hg
  have hgauss : Tendsto (fun R : ℝ ↦
      (∫ x : ℝ in 0..R, (Real.exp (-x^2/2) : ℂ)) * w) atTop (𝓝 ((√(π/2) : ℂ)*w)) := by
    convert ((Complex.continuous_ofReal.tendsto _).comp hg).mul_const w using 1
    ext R
    simp only [Function.comp_apply, id_eq]
    rw [intervalIntegral.integral_ofReal]
    congr 1
    apply congrArg Complex.ofReal
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    congr 1
    ring
  apply hgauss.congr_dist
  apply squeeze_zero' (g := fun R : ℝ ↦ π / (2*R)) (Eventually.of_forall fun _ ↦ dist_nonneg)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    simpa only [dist_comm, dist_eq_norm] using fresnel_rotation_bound hR
  · simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (π * (2:ℝ)⁻¹)

/-- Scaling the fixed right endpoint gives the endpoint stationary phase
constant used in (A.7). -/
theorem tendsto_scaled_fresnel {a : ℝ} (ha : 0 < a) :
    Tendsto (fun r : ℝ ↦ (√r : ℂ) * ∫ s : ℝ in 0..a, cexp (-I * r * s^2 / 2)) atTop
      (𝓝 ((√(π/2) : ℂ) * cexp (-I * (π/4 : ℝ)))) := by
  have ht := tendsto_fresnel_integral.comp (Real.tendsto_sqrt_atTop.atTop_mul_const ha)
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  have h := intervalIntegral.smul_integral_comp_mul_left
    (a := 0) (b := a) (fun s : ℝ ↦ cexp (-I * s^2 / 2)) (√r)
  rw [mul_zero] at h
  change (∫ s : ℝ in 0..√r * a, cexp (-I * s^2 / 2)) = _
  rw [← h, Complex.real_smul]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  congr 1
  rw [Complex.ofReal_mul, mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt hr.le]
  ring

/-- Uniform remainder for the finite-endpoint Fresnel integral in (A.7). -/
theorem fresnel_integral_error {R : ℝ} (hR : 0 < R) :
    ‖(∫ s : ℝ in 0..R, cexp (-I * s^2 / 2)) -
      (√(π/2) : ℂ) * cexp (-I * (π/4 : ℝ))‖ ≤ (π/2 + 2)/R := by
  let G (x : ℝ) := Real.exp (-x^2/2)
  let w := cexp (-I * (π/4 : ℝ))
  have Gi : Integrable G := by
    convert integrable_exp_neg_mul_sq (b := 1/2) (by norm_num) using 1
    ext x
    dsimp [G]
    congr 1
    ring
  have total : (∫ x in Ioi 0, G x) = √(π/2) := by
    have hg : G = fun x : ℝ ↦ Real.exp (-(1/2)*x^2) := by
      funext x
      dsimp [G]
      congr 1
      ring
    rw [hg, integral_gaussian_Ioi]
    nlinarith [Real.sq_sqrt (show 0 ≤ π/(1/2:ℝ) by positivity),
      Real.sq_sqrt (show 0 ≤ π/2 by positivity), Real.sqrt_nonneg (π/(1/2:ℝ)),
      Real.sqrt_nonneg (π/2)]
  have ht : (∫ x in Ioi R, G x) ≤ 2/R := by
    have hn : -R/2 < 0 := by linarith
    calc
      _ ≤ ∫ x in Ioi R, Real.exp ((-R/2)*x) := by
        apply setIntegral_mono_on Gi.integrableOn (integrableOn_exp_mul_Ioi hn _) measurableSet_Ioi
        intro x hx
        apply Real.exp_le_exp.mpr
        nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_lt hx)) (hR.trans hx).le]
      _ = -Real.exp ((-R/2)*R) / (-R/2) := integral_exp_mul_Ioi hn R
      _ ≤ _ := by
        field_simp [hR.ne', hR]
        exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg R])
  have hsplit := intervalIntegral.integral_interval_add_Ioi (a := 0) (b := R)
    Gi.integrableOn Gi.integrableOn
  rw [total] at hsplit
  have hnn : 0 ≤ ∫ x in Ioi R, G x := integral_nonneg (fun _ ↦ (Real.exp_pos _).le)
  have htail : ‖(∫ x : ℝ in 0..R, (G x : ℂ)) * w - (√(π/2) : ℂ)*w‖ ≤ 2/R := by
    rw [← sub_mul, norm_mul, show ‖w‖ = 1 by simp [w, Complex.norm_exp], mul_one,
      intervalIntegral.integral_ofReal, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (by linarith)]
    linarith
  calc
    _ ≤ ‖(∫ s : ℝ in 0..R, cexp (-I * s^2 / 2)) - (∫ x : ℝ in 0..R, (G x : ℂ))*w‖ +
        ‖(∫ x : ℝ in 0..R, (G x : ℂ))*w - (√(π/2) : ℂ)*w‖ := norm_sub_le_norm_sub_add_norm_sub ..
    _ ≤ π/(2*R) + 2/R := add_le_add (fresnel_rotation_bound hR) htail
    _ = _ := by ring

/-- The fixed-endpoint Fresnel integral, including its order `1/r` remainder. -/
theorem scaled_fresnel_error {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ‖(∫ s : ℝ in 0..a, cexp (-I * r * s^2 / 2)) -
      (√(π/2) : ℂ) * cexp (-I * (π/4 : ℝ)) / (√r : ℂ)‖ ≤ ((π/2 + 2)/a)/r := by
  have hs := Real.sqrt_pos.mpr hr
  have hn : (√r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have h := fresnel_integral_error (mul_pos hs ha)
  have hscale := intervalIntegral.smul_integral_comp_mul_left
    (a := 0) (b := a) (fun s : ℝ ↦ cexp (-I * s^2 / 2)) (√r)
  rw [mul_zero, Complex.real_smul] at hscale
  have heq (s : ℝ) : cexp (-I * (↑(√r * s) : ℂ)^2 / 2) =
      cexp (-I * r * s^2 / 2) := by
    rw [Complex.ofReal_mul, mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt hr.le]
    congr 1
    ring
  simp_rw [heq] at hscale
  rw [← hscale] at h
  apply (mul_le_mul_iff_right₀ hs).mp
  have hnorm (z : ℂ) : √r * ‖z‖ = ‖(√r : ℂ) * z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
  rw [hnorm, mul_sub, mul_div_cancel₀ _ hn]
  refine h.trans_eq ?_
  field_simp
  exact (Real.sq_sqrt hr.le).symm

end CriticalPoint
