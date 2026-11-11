module

public import CriticalPoint.Analysis.HelmholtzBesselExpansion
public import CriticalPoint.Analysis.HelmholtzEnergyDilation
import CriticalPoint.Analysis.BesselRadialRecurrence
import CriticalPoint.Analysis.BesselAngularIntegral
import Mathlib.Tactic

/-! Interior derivative estimate for the planar Helmholtz equation. -/

public section
open Complex Set Filter Metric MeasureTheory
open scoped ContDiff Topology Real
namespace CriticalPoint

private theorem bessel_deriv_zero (m : ℤ) :
    HasDerivAt (fun r : ℝ ↦ besselJ m r)
      (((if m = 1 then 1 else 0) - (if m = -1 then 1 else 0)) / 2 : ℂ) 0 := by
  have hb (r : ℝ) : (↑(besselJ m r).re : ℂ) = besselJ m r := by
    rw [besselJ_eq_integral_cos, ofReal_re]
  have h := ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_besselJ_re_adjacent m 0)
  have hm : ((m - 1 : ℤ) : ℂ) = 0 ↔ m = 1 := by exact_mod_cast (sub_eq_zero : m - 1 = 0 ↔ m = 1)
  have hp : ((m + 1 : ℤ) : ℂ) = 0 ↔ m = -1 := by
    exact_mod_cast (show m + 1 = 0 ↔ m = -1 by omega)
  change HasDerivAt (fun r : ℝ ↦ (↑(besselJ m r).re : ℂ)) _ 0 at h
  simp only [hb] at h
  convert h using 1
  simp only [ofReal_zero, besselJ_zero, hm, hp, ofRealCLM_apply]
  split_ifs <;> norm_num

private theorem angularFourierMode_norm_le {U : ℂ → ℝ} {r M : ℝ} (hr : 0 ≤ r)
    (hb : ∀ z : ℂ, ‖z‖ = r → |U z| ≤ M) (m : ℤ) :
    ‖angularFourierMode U m r‖ ≤ M := by
  rw [angularFourierMode, circle_fourier_mode_integral, norm_mul, norm_inv, norm_mul]
  have h : ‖∫ t : ℝ in 0..2 * π, (U ((r : ℂ) * exp (t * I)) : ℂ) *
      exp (-(m : ℂ) * t * I)‖ ≤ M * |2 * π - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ ↦ by
      simpa [norm_mul, Complex.norm_exp, ← Complex.ofReal_mul] using
        hb ((r : ℂ) * exp (t * I)) (by simp [Complex.norm_exp, abs_of_nonneg hr]))
  simp only [norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, norm_ofNat]
  apply (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq
  rw [sub_zero, abs_of_pos Real.two_pi_pos]
  field_simp

/-- On a fixed circle inside the unit disk, the two first angular coefficients
bound the full differential at the center, uniformly over all solutions. -/
theorem exists_helmholtz_gradient_circle_bound :
    ∃ r ∈ Ioo (0 : ℝ) 1, ∃ K > (0 : ℝ), ∀ U : ℂ → ℝ, ContDiff ℝ ∞ U →
      (∀ z, -Laplacian.laplacian U z = U z) → ∀ M : ℝ, 0 ≤ M →
      (∀ z : ℂ, ‖z‖ = r → |U z| ≤ M) → ‖fderiv ℝ U 0‖ ≤ K * M := by
  have hlt : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1 := nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  obtain ⟨r, ⟨hr, hr'⟩, hn⟩ := (((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and
    hlt).and (besselJ_int_ne_zero_near_zero 1)).exists
  let B := ‖besselJ (1 : ℤ) r‖
  have hB : 0 < B := norm_pos_iff.mpr hn
  refine ⟨r, ⟨hr, hr'⟩, B⁻¹, inv_pos.mpr hB, ?_⟩
  intro U hU he M hM hb
  obtain ⟨c, ⟨hc, hsym, _⟩, _⟩ := existsUnique_helmholtz_bessel_coefficients U hU he
  let L := fderiv ℝ U 0
  have hcoeff (m : ℤ) : angularFourierMode L m 1 =
      c m * (((if m = 1 then 1 else 0) - (if m = -1 then 1 else 0)) / 2 : ℂ) := by
    rw [← (angularFourierMode_hasDerivAt_zero hU m).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Ici 0 0 le_rfl)]
    apply HasDerivWithinAt.derivWithin _ (uniqueDiffOn_Ici 0 0 le_rfl)
    exact ((bessel_deriv_zero m).const_mul (c m)).hasDerivWithinAt.congr
      (fun x hx ↦ hc m x hx) (hc m 0 le_rfl)
  have hnorm : ‖c 1‖ ≤ B⁻¹ * M := by
    rw [← div_eq_inv_mul]
    apply (le_div_iff₀ hB).mpr
    change ‖c 1‖ * ‖besselJ (1 : ℤ) r‖ ≤ M
    rw [← norm_mul, ← hc 1 r hr.le]
    exact angularFourierMode_norm_le hr.le hb 1
  have hneg : ‖c (-1)‖ = ‖c 1‖ := by simpa using congrArg norm (hsym 1)
  have huv (z : ℂ) (hz : ‖z‖ = 1) : ‖L z‖ ≤ B⁻¹ * M := by
    have hs := hasSum_circle_fourier_modes L L.contDiff 1 hz
    have hsum : (L z : ℂ) = ∑ m ∈ ({1,-1} : Finset ℤ),
        angularFourierMode L m 1 * z ^ m := by
      apply HasSum.unique (by simpa [angularFourierMode] using hs)
      apply hasSum_sum_of_ne_finset_zero
      intro m hm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      change angularFourierMode L m 1 * z ^ m = 0
      simp [hcoeff, hm.1, hm.2]
    have hh := congrArg norm hsum
    simp only [norm_real, Real.norm_eq_abs] at hh
    change |L z| ≤ _
    rw [hh]
    simp only [Finset.sum_insert (by decide : (1:ℤ) ∉ ({-1} : Finset ℤ)),
      Finset.sum_singleton, hcoeff]
    apply (norm_add_le ..).trans
    norm_num [norm_mul, norm_div, hz, hneg, norm_zpow]
    linarith
  apply L.opNorm_le_bound (mul_nonneg (inv_nonneg.mpr hB.le) hM)
  intro x
  by_cases hx : x = 0
  · simp [hx]
  have hx' := norm_pos_iff.mpr hx
  have h := huv (‖x‖⁻¹ • x) (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx'.le),
    inv_mul_cancel₀ hx'.ne'])
  rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx'.le), ← div_eq_inv_mul] at h
  exact (div_le_iff₀ hx').mp h

/-- Squaring a power bound for a Helmholtz solution also bounds its full
energy with twice the exponent, both for growth and for decay. -/
theorem helmholtz_energy_of_power_bound {U : ℂ → ℝ} (hU : ContDiff ℝ ∞ U)
    (he : ∀ z, -Laplacian.laplacian U z = U z)
    {δ C : ℝ} (hC : 0 < C) (hb : ∀ x, |U x| ≤ C * (1 + ‖x‖) ^ δ) :
    ∃ B > (0 : ℝ), ∀ x, helmholtzEnergy U x ≤ B * (1 + ‖x‖) ^ (δ + δ) := by
  obtain ⟨r, hr, K, hK, hgrad⟩ := exists_helmholtz_gradient_circle_bound
  let A := K * C * (2 : ℝ) ^ |δ|
  refine ⟨C ^ 2 + A ^ 2, by positivity, ?_⟩
  intro x
  let V (z : ℂ) := U (x + z)
  have hs : ContDiff ℝ ∞ V := hU.comp (contDiff_const.add contDiff_id)
  have heV (z : ℂ) : -Laplacian.laplacian V z = V z := by
    simpa only [V, InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane,
      iteratedFDeriv_comp_add_left] using he (x + z)
  let P := (1 + ‖x‖) ^ δ
  have hP : 0 < P := Real.rpow_pos_of_pos (by positivity) _
  have hcircle (z : ℂ) (hz : ‖z‖ = r) : |V z| ≤ C * (2:ℝ)^|δ| * P := by
    apply (hb (x + z)).trans
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hC.le
    rcases le_total 0 δ with hδ | hδ
    · rw [abs_of_nonneg hδ, ← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2)
        (by positivity : (0:ℝ) ≤ 1 + ‖x‖)]
      apply Real.rpow_le_rpow (by positivity) _ hδ
      linarith [norm_add_le x z, hr.2, norm_nonneg x]
    · have hb' : (1 + ‖x‖) / 2 ≤ 1 + ‖x+z‖ := by
        have ht : ‖x‖ ≤ ‖x+z‖ + ‖z‖ := by simpa using norm_sub_le (x+z) z
        linarith [norm_nonneg (x+z), hr.2]
      refine (Real.rpow_le_rpow_of_nonpos (by positivity) hb' hδ).trans_eq ?_
      rw [div_eq_inv_mul, Real.mul_rpow (by positivity) (by positivity),
        Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), abs_of_nonpos hδ]
  have hG := hgrad V hs heV _ (by positivity) hcircle
  have hd : fderiv ℝ V 0 = fderiv ℝ U x := by simp [V, fderiv_comp_add_left]
  rw [hd] at hG
  have hD : ‖fderiv ℝ U x‖ ≤ A * P := hG.trans_eq (by dsimp [A]; ring)
  have hP2 : P ^ 2 = (1 + ‖x‖) ^ (δ + δ) := by
    rw [sq, ← Real.rpow_add (by positivity : 0 < 1 + ‖x‖)]
  have hvalue := mul_self_le_mul_self (abs_nonneg _) (hb x)
  have hderiv := mul_self_le_mul_self (norm_nonneg _) hD
  change (U x)^2 + ‖fderiv ℝ U x‖^2 ≤ _
  rw [← hP2]
  change |U x| * |U x| ≤ (C * P) * (C * P) at hvalue
  nlinarith [sq_abs (U x)]

/-- The interior Helmholtz estimate upgrades subpolynomial growth of the
solution to the same assertion for its full energy (Proposition 7.2). -/
theorem helmholtz_energy_polynomial_growth {U : ℂ → ℝ} (hU : ContDiff ℝ ∞ U)
    (he : ∀ z, -Laplacian.laplacian U z = U z)
    (hg : ∀ ε : ℝ, 0 < ε → ∃ C > (0 : ℝ), ∀ x, |U x| ≤ C * (1 + ‖x‖) ^ ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ x, helmholtzEnergy U x ≤ C * (1 + ‖x‖) ^ ε := by
  obtain ⟨C, hC, hb⟩ := hg (ε / 2) (half_pos hε)
  simpa only [add_halves] using helmholtz_energy_of_power_bound hU he hC hb

end CriticalPoint
