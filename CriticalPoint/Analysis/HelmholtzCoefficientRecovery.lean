module

public import CriticalPoint.Analysis.AngularCoefficientRecovery
public import CriticalPoint.Analysis.BesselGeneratingSeries
import Mathlib.Tactic

/-! Recovery of the angular coefficients of the planar limit, Proposition 7.4. -/

public section
open Complex

namespace CriticalPoint

private theorem affine_bessel_sum (c : ℤ → ℂ) {ζ A B : ℂ}
    (hc : ∀ m : ℤ, ζ ^ m * c m = A + (-1 : ℂ) ^ m * star A +
      m * (B - (-1 : ℂ) ^ m * star B)) (r : ℝ) (z : ℂ) (hz : ‖z‖ = 1) :
    HasSum (fun m : ℤ ↦ c m * besselJ m r * (ζ*z) ^ m)
      (2 * ((A + (r*z.re) * B) * exp ((r*z.im : ℝ) * I)).re : ℝ) := by
  have hn : z ≠ 0 := fun he ↦ by simp [he] at hz
  let v : ℂ := r/2*(z-z⁻¹)
  let t : ℂ := r/2*(z+z⁻¹)
  have hv : v = (r*z.im : ℝ) * I := by
    dsimp [v]
    rw [Complex.inv_eq_conj hz]
    apply Complex.ext <;> simp [Complex.div_ofNat_re, Complex.div_ofNat_im]
    ring
  have ht : t = (r*z.re : ℝ) := by
    dsimp [t]
    rw [Complex.inv_eq_conj hz]
    apply Complex.ext <;> simp [Complex.div_ofNat_re, Complex.div_ofNat_im]
    ring
  have h₁ := hasSum_besselJ_generating r z hn
  have h₂ := hasSum_besselJ_generating r (-z) (neg_ne_zero.mpr hn)
  have h₃ := hasSum_besselJ_generating_firstMoment r z hn
  have h₄ := hasSum_besselJ_generating_firstMoment r (-z) (neg_ne_zero.mpr hn)
  have hi : ((r : ℂ)/2)*(-z-(-z)⁻¹) = -v := by simp [v]; ring
  have hj : ((r : ℂ)/2)*(-z+(-z)⁻¹) = -t := by simp [t]; ring
  rw [hi] at h₂ h₄
  rw [hj] at h₄
  have hsum := (((h₁.mul_left A).add (h₂.mul_left (star A))).add (h₃.mul_left B)).sub
    (h₄.mul_left (star B))
  have hs : HasSum (fun m : ℤ ↦ c m * besselJ m r * (ζ*z) ^ m)
      (A * exp v + star A * exp (-v) + B * (t * exp v) - star B * (-t * exp (-v))) := by
    apply hsum.congr_fun
    intro m
    simp only [mul_zpow, ← neg_one_mul z, mul_zpow]
    rw [show c m * besselJ m r * (ζ ^ m * z ^ m) =
      (ζ ^ m * c m) * (besselJ m r * z ^ m) by ring, hc]
    ring
  have hconj : star (exp v) = exp (-v) := by
    change (starRingEnd ℂ) (exp v) = _
    rw [← Complex.exp_conj, hv]
    simp
  rw [ht, ← hconj] at hs
  rw [← hv, ← Complex.ofReal_mul, ← Complex.add_conj ((A + ↑(r*z.re)*B) * exp v)]
  convert hs using 1
  simp only [map_mul, map_add, starRingEnd_apply, show star (↑(r*z.re) : ℂ) = ↑(r*z.re) from Complex.conj_ofReal _]
  ring

private theorem affine_slope_zero (a b C D : ℝ)
    (h : ∀ x : ℝ, (a + x*b)^2 ≤ C + D*|x|) : b = 0 := by
  by_contra hb
  have hb' := sq_pos_of_ne_zero hb
  obtain ⟨n, hn⟩ := exists_nat_gt ((|C| + |D| + 1) / b^2 + 1)
  have hn1 : 1 ≤ (n : ℝ) := by
    have : 0 ≤ (|C| + |D| + 1) / b^2 := by positivity
    linarith
  have hpn := h n
  have hnn := h (-(n : ℝ))
  rw [abs_of_nonneg (by linarith)] at hpn
  rw [abs_neg, abs_of_nonneg (by linarith)] at hnn
  have hlarge : |C| + |D| + 1 < (n : ℝ) * b^2 := (div_lt_iff₀ hb').mp (by linarith)
  have hC : C ≤ |C| * n := (le_abs_self C).trans (le_mul_of_one_le_right (abs_nonneg C) hn1)
  have hD : D * n ≤ |D| * n := by gcongr; exact le_abs_self _
  nlinarith [mul_lt_mul_of_pos_right hlarge (show (0 : ℝ) < n by linarith),
    sq_nonneg a]

/-- Proposition 7.4 for a Fourier–Bessel expansion of the planar limit.
The growth assumption is the case ε = 1 of Proposition 7.2. The excluded
family is the real plane wave in coordinates rotated by the unit number ζ. -/
theorem helmholtz_angular_coefficient_recovery (U : ℂ → ℝ) (c : ℤ → ℂ)
    (hn : c ≠ 0) (hs : ∀ m, c (-m) = (-1 : ℂ) ^ m * star (c m))
    (hexp : ∀ r : ℝ, 0 ≤ r → ∀ z : ℂ, ‖z‖ = 1 →
      HasSum (fun m : ℤ ↦ c m * besselJ m r * z ^ m) (U (r*z) : ℂ))
    (hg : ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, U w ^ 2 ≤ C * (1 + ‖w‖))
    (hwave : ∀ ζ A : ℂ, ‖ζ‖ = 1 →
      ¬ ∀ w : ℂ, U (ζ*w) = 2 * (A * exp (w.im * I)).re) :
    ∃ (n : ℕ) (_ : n ≤ 3) (j : Fin n → ℤ) (η : Fin n → ℂ),
      ∀ m, c m = ∑ i, η i * angularProductColumn c (j i) m := by
  apply angular_coefficients_of_no_repeated_root
  intro α hα
  by_contra! hall
  obtain ⟨ζ, A, B, hζ, _, hcoeff⟩ := angular_coefficients_of_repeated_root c hn hs hα hall
  have polar (r : ℝ) (hr : 0 ≤ r) (z : ℂ) (hz : ‖z‖ = 1) :
      U (ζ*(r*z)) = 2 * ((A + (r*z.re)*B) * exp ((r*z.im : ℝ)*I)).re := by
    have h := (hexp r hr (ζ*z) (by simp [hζ, hz])).unique
      (affine_bessel_sum c hcoeff r z hz)
    rw [show (r : ℂ)*(ζ*z) = ζ*(r*z) by ring] at h
    exact Complex.ofReal_injective h
  have hU (w : ℂ) : U (ζ*w) = 2 * ((A + w.re*B) * exp (w.im*I)).re := by
    by_cases hw : w = 0
    · simpa [hw] using polar 0 le_rfl 1 (by simp)
    have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hne : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    let z := w / (‖w‖ : ℂ)
    have hz : ‖z‖ = 1 := by simp [z, hpos.ne']
    have he : (‖w‖ : ℂ)*z = w := by dsimp [z]; field_simp
    have hre : ‖w‖ * z.re = w.re := by simpa using congrArg re he
    have him : ‖w‖ * z.im = w.im := by simpa using congrArg im he
    have h := polar ‖w‖ hpos.le z hz
    rwa [he, ← Complex.ofReal_mul, hre, him] at h
  obtain ⟨C, hC, hbound⟩ := hg
  have hline (x y : ℝ) :
      (2 * ((A + (x : ℂ)*B) * exp ((y : ℂ)*I)).re)^2 ≤ C*(1+|y|) + C*|x| := by
    let w : ℂ := x + y*I
    have h := hbound (ζ*w)
    rw [hU, norm_mul, hζ, one_mul] at h
    have hx : w.re = x := by simp [w]
    have hy : w.im = y := by simp [w]
    rw [hx, hy] at h
    have hnorm : ‖w‖ ≤ |x|+|y| := by
      simpa [w, norm_mul, Real.norm_eq_abs] using norm_add_le (x : ℂ) ((y : ℂ)*I)
    calc _ ≤ _ := h
         _ ≤ C*(1+(|x|+|y|)) := by gcongr
         _ = _ := by ring
  have hBre : B.re = 0 := by
    have h := affine_slope_zero (2*A.re) (2*B.re) C C (fun x ↦ by
      have hh := hline x 0
      simp at hh
      convert hh using 2
      ring)
    linarith
  have hBim : B.im = 0 := by
    have h := affine_slope_zero (-2*A.im) (-2*B.im) (C*(1+|Real.pi/2|)) C (fun x ↦ by
      have hh := hline x (Real.pi/2)
      rw [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I] at hh
      simp at hh
      convert hh using 2
      ring)
    linarith
  have hB : B = 0 := Complex.ext hBre hBim
  exact hwave ζ A hζ (fun w ↦ by simpa [hB] using hU w)

end CriticalPoint
