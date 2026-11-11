module

public import CriticalPoint.Analysis.BesselODE
public import CriticalPoint.Analysis.BesselRegularSolution
public import CriticalPoint.Analysis.CircleFourierReconstruction
public import CriticalPoint.Analysis.HelmholtzAngularODE
import CriticalPoint.Analysis.BesselAngularIntegral
import Mathlib.Tactic

/-! Fourier–Bessel coefficients of a smooth entire planar Helmholtz solution (Lemma A.10). -/

public section
open Complex Filter Set MeasureTheory
open scoped ContDiff Topology
namespace CriticalPoint

private theorem exists_pos_besselJ_ne (m : ℤ) : ∃ r : ℝ, 0 < r ∧ besselJ m r ≠ 0 :=
  ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and
    (besselJ_int_ne_zero_near_zero m)).exists

/-- The angular Fourier transform of `U` determines a unique sequence of Bessel
coefficients. Its real symmetry and pointwise expansion hold on every circle. -/
theorem existsUnique_helmholtz_bessel_coefficients (U : ℂ → ℝ) (hU : ContDiff ℝ ∞ U)
    (he : ∀ z, -Laplacian.laplacian U z = U z) :
    ∃! c : ℤ → ℂ,
      (∀ m r, 0 ≤ r → angularFourierMode U m r = c m * besselJ m r) ∧
      (∀ m, c (-m) = (-1 : ℂ) ^ m * star (c m)) ∧
      ∀ r : ℝ, 0 ≤ r → ∀ z : ℂ, ‖z‖ = 1 →
        HasSum (fun m : ℤ ↦ c m * besselJ m r * z ^ m) (U ((r : ℂ) * z) : ℂ) := by
  have hc (m : ℤ) := exists_proportional_regular_bessel_solution m (angularFourierMode U m)
    (fun r : ℝ ↦ besselJ m r) ((angularFourierMode_contDiff hU m).of_le (by simp))
    (by
      have han : ContDiff ℂ 2 (besselJ (m : ℂ)) :=
        contDiff_iff_contDiffAt.mpr fun z ↦ (analyticAt_besselJ_int m (x := z)).contDiffAt
      exact (han.restrict_scalars ℝ).comp ofRealCLM.contDiff)
    (fun r _ ↦ angularFourierMode_ode hU he m r) (fun r _ ↦ besselJ_int_radial_ode m r)
    (exists_pos_besselJ_ne m)
  choose c hc using hc
  refine ⟨c, ⟨hc, ?_, ?_⟩, ?_⟩
  · intro m
    obtain ⟨r, hr, hne⟩ := exists_pos_besselJ_ne m
    have h : angularFourierMode U (-m) r = star (angularFourierMode U m r) :=
      circle_fourier_mode_neg U r m
    rw [hc (-m) r hr.le, hc m r hr.le, star_mul', Int.cast_neg, besselJ_neg_int] at h
    have hb : star (besselJ m r) = besselJ m r := by
      rw [besselJ_eq_integral_cos]; exact Complex.conj_ofReal _
    rw [hb] at h
    have hp : (-1 : ℂ)^m * (-1 : ℂ)^m = 1 := by rw [← mul_zpow]; simp
    apply mul_right_cancel₀ hne
    linear_combination (norm := ring_nf) (-1 : ℂ)^m * h - c (-m) * besselJ m r * hp
  · intro r hr z hz
    exact (hasSum_circle_fourier_modes U (hU.of_le (by simp)) r hz).congr_fun
      (fun m ↦ congrArg (· * z^m) (hc m r hr).symm)
  · rintro c' ⟨hc', _, _⟩
    funext m
    obtain ⟨r, hr, hne⟩ := exists_pos_besselJ_ne m
    exact mul_right_cancel₀ hne ((hc' m r hr.le).symm.trans (hc m r hr.le))

/-- Integrating a pointwise Bessel expansion recovers the coefficient of each
mode. Absolute summability on a circle already follows by evaluating at direction one. -/
theorem angularFourierMode_eq_of_bessel_series (U : ℂ → ℝ) (c : ℤ → ℂ) (r : ℝ)
    (hs : ∀ z : ℂ, ‖z‖ = 1 → HasSum (fun m : ℤ ↦ c m * besselJ m r * z ^ m)
      (U ((r : ℂ) * z) : ℂ)) (m : ℤ) :
    angularFourierMode U m r = c m * besselJ m r := by
  let a (n : ℤ) := c n * besselJ n r
  let F (n : ℤ) (t : ℝ) := a n * exp (((n-m : ℤ) : ℂ) * I * t)
  have hnorm : Summable (fun n : ℤ ↦ ‖a n‖) := by simpa [a] using (hs 1 (by simp)).summable.norm
  have hsum (t : ℝ) : HasSum (fun n ↦ F n t)
      ((U ((r : ℂ) * exp (↑t * I)) : ℂ) * exp (-(m : ℂ) * t * I)) := by
    apply ((hs (exp (t*I)) (by simp [norm_exp])).mul_right (exp (-(m : ℂ)*t*I))).congr_fun
    intro n
    dsimp [F, a]
    rw [← exp_int_mul, mul_assoc (c n * besselJ n r), ← exp_add]
    congr 2
    push_cast
    ring
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence
    (a := 0) (b := 2*Real.pi) (μ := volume) (F := F) (fun n _ ↦ ‖a n‖)
    (fun n ↦ (show Continuous (F n) by dsimp [F]; fun_prop).aestronglyMeasurable)
    (fun n ↦ ae_of_all _ fun t _ ↦ by simp [F, norm_exp])
    (ae_of_all _ fun _ _ ↦ hnorm) intervalIntegrable_const (ae_of_all _ fun t _ ↦ hsum t)
  have hmode (k : ℤ) : (∫ t : ℝ in 0..2*Real.pi, exp ((k : ℂ)*I*t)) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
    split_ifs with hk
    · subst k
      simp [real_smul]
    · rw [integral_exp_mul_complex (mul_ne_zero (Int.cast_ne_zero.mpr hk) I_ne_zero)]
      push_cast
      rw [show (k : ℂ) * I * (2 * (Real.pi : ℂ)) = k * (2*Real.pi*I) by ring,
        exp_int_mul_two_pi_mul_I]
      simp
  have hin (n : ℤ) : (∫ t : ℝ in 0..2*Real.pi, F n t) =
      if n = m then a m * (2 * Real.pi) else 0 := by
    dsimp only [F]
    rw [intervalIntegral.integral_const_mul, hmode]
    by_cases heq : n = m <;> simp [heq, sub_eq_zero]
  simp_rw [hin] at h
  rw [angularFourierMode, circle_fourier_mode_integral, ← h.tsum_eq]
  simp [a]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

/-- The coefficient sequence is unique among all pointwise Fourier–Bessel
expansions on circles. -/
theorem existsUnique_helmholtz_bessel_expansion (U : ℂ → ℝ) (hU : ContDiff ℝ ∞ U)
    (he : ∀ z, -Laplacian.laplacian U z = U z) :
    ∃! c : ℤ → ℂ, ∀ r : ℝ, 0 ≤ r → ∀ z : ℂ, ‖z‖ = 1 →
      HasSum (fun m : ℤ ↦ c m * besselJ m r * z ^ m) (U ((r : ℂ)*z) : ℂ) := by
  obtain ⟨c, hc, -⟩ := existsUnique_helmholtz_bessel_coefficients U hU he
  refine ⟨c, hc.2.2, fun c' hc' ↦ ?_⟩
  funext m
  obtain ⟨r, hr, hne⟩ := exists_pos_besselJ_ne m
  exact mul_right_cancel₀ hne ((angularFourierMode_eq_of_bessel_series U c' r (hc' r hr.le) m).symm.trans
    (hc.1 m r hr.le))

end CriticalPoint
