module

public import CriticalPoint.Analysis.HankelRadialMode
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic

/-! The radial Cauchy–Schwarz bounds for the split Hankel pairing in §7. -/

public section
open MeasureTheory Set Finset
open scoped ENNReal

namespace CriticalPoint

/-- Cauchy–Schwarz for the bilinear radial pairing of Fourier coefficients with a kernel. -/
theorem norm_integral_radial_mul_sq_le {f g : ℝ → ℂ} {μ : Measure ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖∫ r, f r * g r ∂μ‖ ^ 2 ≤
      (∫ r, ‖f r‖ ^ 2 ∂μ) * (∫ r, ‖g r‖ ^ 2 ∂μ) := by
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (f := f) (g := g) (by simpa using hf) (by simpa using hg)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at h
  have ht := norm_integral_le_integral_norm (μ := μ) (fun r ↦ f r * g r)
  simp only [norm_mul] at ht
  have hb := pow_le_pow_left₀ (norm_nonneg _) (ht.trans h) 2
  rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at hb
  exact hb

/-- Bound the finite sum of squared Hankel pairings by a uniform kernel
square norm times the integrated sum of the squared Fourier modes. -/
theorem sum_sq_radial_pairings_le (T : Finset ℤ) (D Z : ℤ → ℝ → ℂ)
    (s : Set ℝ) {A B : ℝ}
    (hD : ∀ m ∈ T, MemLp (D m) 2 (hankelMeasure.restrict s))
    (hZ : ∀ m ∈ T, MemLp (Z m) 2 (hankelMeasure.restrict s))
    (hA : ∀ m ∈ T, (∫ r in s, ‖Z m r‖^2 ∂hankelMeasure) ≤ A)
    (hA₀ : 0 ≤ A) (hB : (∫ r in s, ∑ m ∈ T, ‖D m r‖^2 ∂hankelMeasure) ≤ B) :
    ∑ m ∈ T, ‖∫ r in s, D m r * Z m r ∂hankelMeasure‖^2 ≤ A * B := by
  calc
    _ ≤ ∑ m ∈ T, A * (∫ r in s, ‖D m r‖^2 ∂hankelMeasure) := by
      apply sum_le_sum
      intro m hm
      rw [mul_comm A]
      exact (norm_integral_radial_mul_sq_le (hD m hm) (hZ m hm)).trans
        (mul_le_mul_of_nonneg_left (hA m hm) (integral_nonneg fun _ ↦ sq_nonneg _))
    _ ≤ A * B := by
      rw [← Finset.mul_sum, ← integral_finsetSum]
      · exact mul_le_mul_of_nonneg_left hB hA₀
      · intro m hm
        exact (hD m hm).integrable_norm_pow (by norm_num)

/-- The split in Proposition 7.10, for the normalization
`Hₘ = 2 ∫ Dₘ Zₘ r dr` of Proposition 7.6. -/
theorem sum_sq_hankel_columns_le (T : Finset ℤ) (H : ℤ → ℂ) (D Z : ℤ → ℝ → ℂ)
    (hrep : ∀ m ∈ T, H m = 2 * ∫ r, D m r * Z m r ∂hankelMeasure)
    (s : Set ℝ) (hs : MeasurableSet s) {A B A' B' : ℝ}
    (hD : ∀ m ∈ T, MemLp (D m) 2 hankelMeasure)
    (hZ : ∀ m ∈ T, MemLp (Z m) 2 hankelMeasure)
    (hA : ∀ m ∈ T, (∫ r in s, ‖Z m r‖^2 ∂hankelMeasure) ≤ A)
    (hA' : ∀ m ∈ T, (∫ r in sᶜ, ‖Z m r‖^2 ∂hankelMeasure) ≤ A')
    (hA₀ : 0 ≤ A) (hA₀' : 0 ≤ A')
    (hB : (∫ r in s, ∑ m ∈ T, ‖D m r‖^2 ∂hankelMeasure) ≤ B)
    (hB' : (∫ r in sᶜ, ∑ m ∈ T, ‖D m r‖^2 ∂hankelMeasure) ≤ B') :
    ∑ m ∈ T, ‖H m‖^2 ≤ 8 * (A * B + A' * B') := by
  let inside (m : ℤ) := ∫ r in s, D m r * Z m r ∂hankelMeasure
  let outside (m : ℤ) := ∫ r in sᶜ, D m r * Z m r ∂hankelMeasure
  have hsplit (m : ℤ) (hm : m ∈ T) : ‖H m‖^2 ≤ 8 * (‖inside m‖^2 + ‖outside m‖^2) := by
    have he : (∫ r, D m r * Z m r ∂hankelMeasure) = inside m + outside m :=
      (integral_add_compl hs ((hD m hm).integrable_mul (hZ m hm))).symm
    rw [hrep m hm, he, norm_mul]
    have hb := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (inside m) (outside m)) 2
    norm_num only [Complex.norm_two]
    nlinarith [sq_nonneg (‖inside m‖ - ‖outside m‖)]
  calc
    _ ≤ ∑ m ∈ T, 8 * (‖inside m‖^2 + ‖outside m‖^2) := sum_le_sum hsplit
    _ ≤ 8 * (A * B + A' * B') := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply add_le_add
      · exact sum_sq_radial_pairings_le T D Z s (fun m hm ↦ (hD m hm).restrict _)
          (fun m hm ↦ (hZ m hm).restrict _) hA hA₀ hB
      · exact sum_sq_radial_pairings_le T D Z sᶜ (fun m hm ↦ (hD m hm).restrict _)
          (fun m hm ↦ (hZ m hm).restrict _) hA' hA₀' hB'

end CriticalPoint
