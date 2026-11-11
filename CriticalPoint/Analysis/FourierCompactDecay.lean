module

public import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic

/-! Summable bounds for angular Fourier coefficients on compact parameter sets. -/

public section
open Complex MeasureTheory Real Set
open scoped ContDiff Interval
namespace CriticalPoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

private theorem norm_mode_deriv {f : ℝ → E} (hf : ContDiff ℝ 1 f)
    (hp : f (2 * π) = f 0) (m : ℤ) :
    ‖fourierCoeffOn two_pi_pos (deriv f) m‖ =
      |(m : ℝ)| * ‖fourierCoeffOn two_pi_pos f m‖ := by
  let w (t : ℝ) := fourier (-m) (t : AddCircle (2 * π - 0))
  let a : ℂ := - I * m
  have hw (t : ℝ) : HasDerivAt w (a * w t) t := by
    convert hasDerivAt_fourier_neg (2 * π - 0) m t using 1
    dsimp only [a,w]
    push_cast
    field_simp [pi_ne_zero]
    ring
  have hwc : Continuous w := continuous_iff_continuousAt.mpr fun t ↦ (hw t).continuousAt
  have h := intervalIntegral.integral_smul_deriv_eq_deriv_smul (fun t _ ↦ hw t)
    (fun t _ ↦ (hf.differentiable (by norm_num) t).hasDerivAt)
    ((continuous_const.mul hwc).intervalIntegrable 0 (2 * π))
    ((hf.continuous_deriv (by norm_num)).intervalIntegrable 0 (2 * π))
  have hper : w (2 * π) = w 0 := by
    have he : ((2*π : ℝ) : AddCircle (2*π-0)) = (0 : ℝ) := by
      convert AddCircle.coe_add_period (2*π - 0) (0 : ℝ) using 1
      congr 1
      ring
    exact congrArg (fourier (-m)) he
  simp_rw [hper,hp,sub_self,zero_sub,mul_smul,intervalIntegral.integral_smul] at h
  simp only [fourierCoeffOn_eq_integral, norm_smul]
  dsimp only [w] at h
  rw [h,norm_neg,norm_smul]
  simp [a, norm_mul, mul_left_comm]

omit [CompleteSpace E] in
private theorem norm_mode_le {f : ℝ → E} {C : ℝ} (hC : ∀ t ∈ Icc 0 (2*π), ‖f t‖ ≤ C)
    (m : ℤ) : ‖fourierCoeffOn two_pi_pos f m‖ ≤ C := by
  rw [fourierCoeffOn_eq_integral, sub_zero, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 1/(2*π))]
  apply (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) ?_)
    (by positivity : 0 ≤ 1/(2*π))).trans
  · rw [sub_zero,abs_of_pos two_pi_pos]
    exact le_of_eq (by field_simp)
  · intro t ht
    rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
    exact hC t (by simpa [uIcc_of_le two_pi_pos.le] using uIoc_subset_uIcc ht)

/-- The Fourier coefficients of a smooth periodic family have a common summable
majorant on every compact parameter set. -/
theorem exists_summable_bound_fourierCoeffOn
    (F : ℝ × ℂ → E) (hF : ContDiff ℝ ∞ F)
    (hper : ∀ x, Function.Periodic (fun t ↦ F (t,x)) (2*π))
    (K : Set ℂ) (hK : IsCompact K) :
    ∃ B : ℤ → ℝ, Summable B ∧ ∀ m x, x ∈ K →
      ‖fourierCoeffOn two_pi_pos (fun t ↦ F (t,x)) m‖ ≤ B m := by
  let D (f : ℝ × ℂ → E) (p : ℝ × ℂ) := fderiv ℝ f p (1,0)
  have ds (f : ℝ × ℂ → E) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (D f) :=
    (hf.fderiv_right (by simp)).clm_apply contDiff_const
  have he (f : ℝ × ℂ → E) (hf : ContDiff ℝ ∞ f) (x : ℂ) :
      deriv (fun t ↦ f (t,x)) = fun t ↦ D f (t,x) := by
    funext t
    exact ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      (HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t x))).deriv
  have hcompact := (isCompact_Icc (a := (0:ℝ)) (b := 2*π)).prod hK
  obtain ⟨C₀,h₀⟩ := hcompact.exists_bound_of_continuousOn hF.continuous.continuousOn
  obtain ⟨C₂,h₂⟩ := hcompact.exists_bound_of_continuousOn (ds _ (ds _ hF)).continuous.continuousOn
  let B (m : ℤ) := (if m = 0 then C₀ else 0) + C₂ * (1 / (m : ℝ)^2)
  refine ⟨B, (hasSum_ite_eq (0 : ℤ) C₀).summable.add
    ((Real.summable_one_div_int_pow.mpr (by norm_num : 1 < 2)).mul_left C₂), ?_⟩
  intro m x hx
  by_cases hm : m = 0
  · subst m
    simpa [B] using norm_mode_le (fun t ht ↦ h₀ (t,x) ⟨ht,hx⟩) 0
  · let f (t : ℝ) := F (t,x)
    have hf : ContDiff ℝ ∞ f := hF.comp (contDiff_id.prodMk contDiff_const)
    have hdf := (contDiff_infty_iff_deriv.mp hf).2
    have hp : Function.Periodic f (2*π) := hper x
    have hp' : ∀ t, deriv f (t + 2*π) = deriv f t := fun t ↦ by
      rw [← deriv_comp_add_const, show (fun s ↦ f (s + 2*π)) = f from funext hp]
    have h₁ := norm_mode_deriv (hf.of_le (by simp)) (by simpa using hp 0) m
    have h₁' := norm_mode_deriv (hdf.of_le (by simp)) (by simpa using hp' 0) m
    have hb : ‖fourierCoeffOn two_pi_pos (deriv (deriv f)) m‖ ≤ C₂ := by
      dsimp only [f]
      rw [he _ hF, he _ (ds _ hF)]
      exact norm_mode_le (fun t ht ↦ h₂ (t,x) ⟨ht,hx⟩) m
    rw [h₁', h₁, ← mul_assoc, ← sq, sq_abs] at hb
    simp only [B, ite_eq_right hm, zero_add, mul_one_div]
    exact (le_div_iff₀ (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hm))).mpr
      (by simpa [mul_comm] using hb)

end CriticalPoint
