module

public import CriticalPoint.Analysis.UniformBesselTruncation
public import CriticalPoint.Analysis.FourierBesselAmplitude
public import CriticalPoint.Analysis.DyadicCoefficientTail
public import CriticalPoint.Analysis.FiniteBesselAsymptotic
public import CriticalPoint.Analysis.BesselSquareMoments
import Mathlib.Tactic

/-! The uniform angular expansion in Proposition 7.11. -/

public section
open Complex Filter Finset
open scoped Topology

namespace CriticalPoint

/-- The Fourier–Bessel expansion and the square-tail estimate of Proposition 7.10
give a uniform leading term, with the amplitude computed by its angular series. -/
theorem uniform_fourier_bessel_asymptotic (c : ℤ → ℂ) (U : ℝ → Circle → ℂ)
    (hsym : ∀ m, c (-m) = (-1 : ℂ)^m * star (c m))
    (hU : ∀ r : ℝ, 0 < r → ∀ z : Circle,
      HasSum (fun m : ℤ ↦ c m * besselJ m r * (z : ℂ)^m) (U r z))
    {C : ℝ} (hC : 0 ≤ C) (hsq : ∀ M : ℝ, 1 ≤ M → ∀ T : Finset ℤ,
      (∀ m ∈ T, M < |(m : ℝ)|) → ∑ m ∈ T, ‖c m‖ ^ 2 ≤ C * M ^ (-(3/2) : ℝ))
    {K : ℝ} (hK : 0 ≤ K)
    (hsub : ∀ᶠ r : ℝ in atTop, ∀ m : ℤ, |(m : ℝ)| ≤ r/2 → √r * ‖besselJ m r‖ ≤ K)
    (hfixed : ∀ m : ℤ, Tendsto (fun r : ℝ ↦ (↑(√r) : ℂ) * besselJ m r -
      ((√(2 / Real.pi) * Real.cos (r - Real.pi/4 - m*Real.pi/2) : ℝ) : ℂ))
      atTop (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ r : ℝ in atTop, ∀ z : Circle,
      ‖(↑(√r) : ℂ) * U r z - ((√(2 / Real.pi) *
        (exp ((↑(r - Real.pi/4) : ℂ)*I) * fourierBesselAmplitude c z).re : ℝ) : ℂ)‖ < ε := by
  classical
  let b := √(2 / Real.pi)
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hs := (angular_norm_tail_of_sq_tail c (ε := 1/4) (by norm_num) hC
    (by norm_num; exact hsq)).1
  intro ε hε
  let δ := ε / (3 + b)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨F,hF,ha,ht⟩ := exists_interval_uniform_bessel_tail c hs U hU K hK hsub
    sum_besselJ_norm_sq_le_one (eventually_small_high_modes c C hsq) δ hδ
  let P (m : ℤ) (z : Circle) := (-I)^m * c m * (z:ℂ)^m
  have happ (z : Circle) : ‖fourierBesselAmplitude c z - ∑ m ∈ F, P m z‖ ≤ δ := by
    have hSumm (z : Circle) : Summable (fun m ↦ P m z) := by
      apply hs.of_norm_bounded (fun m ↦ ?_)
      simp [P]
    have hT : Tendsto (fun T : Finset ℤ ↦ ∑ m ∈ T, P m z) atTop
        (𝓝 (fourierBesselAmplitude c z)) := (hSumm z).hasSum
    apply le_of_tendsto ((hT.sub_const (∑ m ∈ F, P m z)).norm)
    filter_upwards [eventually_ge_atTop F] with T hT'
    change ‖(∑ m ∈ T, P m z) - ∑ m ∈ F, P m z‖ ≤ δ
    rw [← sum_sdiff_eq_sub hT']
    refine (norm_sum_le ..).trans ?_
    simpa [P] using (ha (T \ F) sdiff_disjoint).le
  filter_upwards [ht, finite_bessel_uniform_asymptotic F hF c hsym (fun m _ ↦ hfixed m) δ hδ]
    with r hr hf
  intro z
  let FJ := ∑ m ∈ F, c m * besselJ m r * (z:ℂ)^m
  let FP := ∑ m ∈ F, P m z
  let t := exp ((↑(r - Real.pi/4):ℂ)*I)
  have htn : ‖t‖ = 1 := by simp [t, norm_exp]
  have h₁ : ‖(√r : ℂ) * U r z - (√r : ℂ) * FJ‖ ≤ δ := by
    rw [← mul_sub, norm_mul]
    simpa [FJ, abs_of_nonneg (Real.sqrt_nonneg r)] using hr z
  have h₂ : ‖(√r : ℂ) * FJ - ((b * (t * FP).re : ℝ) : ℂ)‖ < δ := hf z
  have h₃ : ‖((b * (t * FP).re : ℝ) : ℂ) -
      ((b * (t * fourierBesselAmplitude c z).re : ℝ) : ℂ)‖ ≤ b * δ := by
    rw [← ofReal_sub, ← mul_sub, ← sub_re, ← mul_sub, norm_real, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg hb]
    apply mul_le_mul_of_nonneg_left _ hb
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul, htn, one_mul, norm_sub_rev]
    exact happ z
  have hsum := dist_triangle ((√r : ℂ) * U r z) ((√r : ℂ) * FJ)
    ((b * (t * fourierBesselAmplitude c z).re : ℝ) : ℂ)
  have hsum' := dist_triangle ((√r : ℂ) * FJ) ((b * (t * FP).re : ℝ) : ℂ)
    ((b * (t * fourierBesselAmplitude c z).re : ℝ) : ℂ)
  have hscale : δ * (3 + b) = ε := div_mul_cancel₀ _ (by positivity)
  change ‖(√r : ℂ) * U r z - ((b * (t * fourierBesselAmplitude c z).re : ℝ) : ℂ)‖ < ε
  simp only [dist_eq_norm] at hsum hsum'
  nlinarith only [hsum, hsum', h₁, h₂, h₃, hscale, hδ]

end CriticalPoint
