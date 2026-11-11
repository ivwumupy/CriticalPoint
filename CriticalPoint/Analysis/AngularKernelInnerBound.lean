module

public import CriticalPoint.Analysis.AngularHankelKernel
import CriticalPoint.Analysis.BesselNonstationary
import Mathlib.Tactic

/-! The inner-radius estimate for the recovery kernels in Proposition 7.10. -/

@[expose] public noncomputable section
open Complex Real Set MeasureTheory

namespace CriticalPoint

/-- The kernel of (7.4), expressed in terms of its compact radial profile. -/
def angularRecoveryKernel (m j : ℤ) : ℝ → ℂ :=
  hankelTransform (m+j-3) ((Ioc (0 : ℝ) 2).indicator (angularKernelProfile (m-j)))

private theorem kernel_inner_pointwise {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ k : ℤ, k ≠ 0 → ∀ x : ℝ, 0 ≤ x → x ≤ |(k:ℝ)| / 2 →
      ‖besselJ k x‖ ≤ C / (k:ℝ)^2)
    {j m : ℤ} {M r : ℝ} (hM : 0 < M) (hj : 2 * |(j:ℝ) - 3| ≤ M)
    (hm : M < |(m:ℝ)|) (hr : 0 ≤ r) (hR : r ≤ M/8) :
    ‖angularRecoveryKernel m j r‖ ≤ 16 * Real.pi * C / M^2 := by
  let k := m+j-3
  have hkcast : (k:ℝ) = (m:ℝ) + ((j:ℝ)-3) := by dsimp [k]; push_cast; ring
  have htri : |(m:ℝ)| ≤ |(k:ℝ)| + |(j:ℝ)-3| := by
    simpa only [hkcast, add_sub_cancel_right] using abs_sub ((k:ℝ)) ((j:ℝ)-3)
  have hk : M/2 < |(k:ℝ)| := by linarith
  have hkabs : 0 < |(k:ℝ)| := by linarith
  have hkn : k ≠ 0 := fun h ↦ by simp [h] at hkabs
  have hs : M^2 ≤ 4*(k:ℝ)^2 := by
    have hh := sq_le_sq₀ hM.le (show 0 ≤ 2*|(k:ℝ)| by positivity) |>.2 (by linarith)
    nlinarith only [hh,sq_abs (k:ℝ)]
  have hbnd : C / (k:ℝ)^2 ≤ 4*C/M^2 := by
    have hkpos : 0 < (k:ℝ)^2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hkn)
    rw [div_le_div_iff₀ hkpos (sq_pos_of_pos hM)]
    linarith [mul_le_mul_of_nonneg_left hs hC, show C*(4*(k:ℝ)^2) = (4*C)*(k:ℝ)^2 by ring]
  rw [angularRecoveryKernel, show angularKernelProfile (m-j) =
      fun ρ ↦ ((ρ * Real.cos (((m-j : ℤ):ℝ) * Real.arccos (ρ/2)) : ℝ) : ℂ) from rfl,
      hankelTransform_angularKernel, norm_mul]
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := Real.pi/2)
    (f := fun t ↦ besselJ ((k:ℤ):ℂ) (↑(2*r*Real.cos t)) *
      ((Real.sin t * Real.cos t ^ 2 * Real.cos (((m-j:ℤ):ℝ)*t) : ℝ) : ℂ))
    (C := 4*C/M^2) (fun t ht ↦ by
      rw [uIoc_of_le (by positivity)] at ht
      have hcos : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [ht.1,Real.pi_pos],ht.2⟩
      have ht' := hB k hkn (2*r*Real.cos t) (by positivity)
        (by nlinarith [mul_le_mul_of_nonneg_left (Real.cos_le_one t) (show 0 ≤ 2*r by positivity)])
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      apply (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (ht'.trans hbnd)
      rw [abs_mul,abs_mul,abs_pow]
      exact (mul_le_mul ((mul_le_mul (Real.abs_sin_le_one t)
        (pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one t)) (by positivity) zero_le_one).trans_eq
        (one_mul 1)) (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
  change ‖(8 : ℂ)‖ * _ ≤ _
  rw [sub_zero, abs_of_nonneg (by positivity)] at hI
  rw [show ‖(8:ℂ)‖ = 8 by norm_num]
  calc
    _ ≤ 8 * (4*C/M^2 * (Real.pi/2)) := mul_le_mul_of_nonneg_left hI (by norm_num)
    _ = 16 * Real.pi * C / M^2 := by ring

/-- With the Bessel estimate of Lemma A.9, the kernel has squared radial mass
of order `R²/M⁴` for each mode outside the cutoff and `R ≤ M/8`. -/
theorem angularRecoveryKernel_inner_le_of_bessel {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ k : ℤ, k ≠ 0 → ∀ x : ℝ, 0 ≤ x → x ≤ |(k:ℝ)| / 2 →
      ‖besselJ k x‖ ≤ C / (k:ℝ)^2)
    {j m : ℤ} {M R : ℝ} (hM : 0 < M) (hj : 2 * |(j:ℝ)-3| ≤ M)
    (hm : M < |(m:ℝ)|) (hR : 0 ≤ R) (hRM : R ≤ M/8) :
    (∫ r in Ioc 0 R, ‖angularRecoveryKernel m j r‖^2 * r) ≤
      (16 * Real.pi * C)^2 * R^2 / M^4 := by
  let D := 16 * Real.pi * C / M^2
  have hmono : (∫ r in Ioc 0 R, ‖angularRecoveryKernel m j r‖^2 * r) ≤
      ∫ r in Ioc 0 R, D^2 * r := by
    apply integral_mono_of_nonneg
    · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := R))] with x hx
      exact mul_nonneg (sq_nonneg _) hx.1.le
    · exact ((continuous_const.mul continuous_id).continuousOn.integrableOn_compact
        (isCompact_Icc (a := 0) (b := R))).mono_set Ioc_subset_Icc_self
    · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := R))] with x hx
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
        (kernel_inner_pointwise hC hB hM hj hm hx.1.le (hx.2.trans hRM)) 2) hx.1.le
  have hid : (∫ r in Ioc 0 R, D^2 * r) = D^2 * (R^2/2) := by
    rw [← intervalIntegral.integral_of_le hR,intervalIntegral.integral_const_mul,integral_id]
    simp
  rw [hid] at hmono
  have hd : D^2 * (R^2 / 2) ≤ D^2 * R^2 := by nlinarith [mul_nonneg (sq_nonneg D) (sq_nonneg R)]
  calc
    _ ≤ D^2 * (R^2 / 2) := by simpa using hmono
    _ ≤ _ := hd.trans_eq (by dsimp [D]; field_simp)

/-- The inner-radius kernel bound of Proposition 7.10 with an explicit constant. -/
theorem angularRecoveryKernel_inner_le {j m : ℤ} {M R : ℝ} (hM : 0 < M)
    (hj : 2 * |(j:ℝ)-3| ≤ M) (hm : M < |(m:ℝ)|) (hR : 0 ≤ R) (hRM : R ≤ M/8) :
    (∫ r in Ioc 0 R, ‖angularRecoveryKernel m j r‖^2 * r) ≤
      (16 * Real.pi * 400)^2 * R^2 / M^4 :=
  angularRecoveryKernel_inner_le_of_bessel (by norm_num) besselJ_nonstationary_bound
    hM hj hm hR hRM

end CriticalPoint
