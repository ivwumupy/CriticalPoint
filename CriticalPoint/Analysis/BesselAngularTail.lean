module

public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! Angular uniformity in the truncation argument of Proposition 7.11. -/

public section
open Complex Filter Finset
open scoped Topology
namespace CriticalPoint

/-- Split the omitted Fourier–Bessel modes at the turning-point cutoff
`|m| = r/2`. The high modes use their square sum, so no pointwise Bessel
bound near the turning point is required. The estimate is uniform in θ. -/
theorem bessel_angular_tail_bound (T : Finset ℤ) (c : ℤ → ℂ) (r θ C : ℝ)
    (hJ : ∀ m ∈ T, |(m : ℝ)| ≤ r / 2 → √r * ‖besselJ m r‖ ≤ C) :
    let low := T.filter fun (m : ℤ) ↦ |(m : ℝ)| ≤ r / 2
    let high := T.filter fun (m : ℤ) ↦ ¬ |(m : ℝ)| ≤ r / 2
    √r * ‖∑ m ∈ T, c m * besselJ m r * exp (↑((m : ℝ) * θ) * I)‖ ≤
      C * (∑ m ∈ low, ‖c m‖) +
      √r * (√(∑ m ∈ high, ‖c m‖ ^ 2) * √(∑ m ∈ high, ‖besselJ m r‖ ^ 2)) := by
  classical
  let low := T.filter fun (m : ℤ) ↦ |(m : ℝ)| ≤ r / 2
  let high := T.filter fun (m : ℤ) ↦ ¬ |(m : ℝ)| ≤ r / 2
  let a (m : ℤ) := ‖c m‖ * ‖besselJ m r‖
  have split : (∑ m ∈ T, a m) = (∑ m ∈ low, a m) + ∑ m ∈ high, a m :=
    (Finset.sum_filter_add_sum_filter_not T (fun (m : ℤ) ↦ |(m : ℝ)| ≤ r / 2) a).symm
  have hlo : √r * ∑ m ∈ low, a m ≤ C * ∑ m ∈ low, ‖c m‖ := by
    simp only [Finset.mul_sum]
    apply sum_le_sum
    intro m hm
    obtain ⟨hT, hmr⟩ := mem_filter.mp hm
    calc √r * a m = ‖c m‖ * (√r * ‖besselJ m r‖) := by dsimp [a]; ring
         _ ≤ ‖c m‖ * C := by gcongr; exact hJ m hT hmr
         _ = _ := mul_comm ..
  have hhi := Real.sum_mul_le_sqrt_mul_sqrt high (fun m ↦ ‖c m‖) (fun m ↦ ‖besselJ m r‖)
  have ht : ‖∑ m ∈ T, c m * besselJ m r * exp (↑((m : ℝ) * θ) * I)‖ ≤ ∑ m ∈ T, a m := by
    apply (norm_sum_le ..).trans
    simp [a, Complex.norm_exp]
  calc _ ≤ √r * ∑ m ∈ T, a m := by gcongr
       _ = √r * (∑ m ∈ low, a m) + √r * ∑ m ∈ high, a m := by rw [split, mul_add]
       _ ≤ _ := add_le_add hlo (mul_le_mul_of_nonneg_left hhi (Real.sqrt_nonneg _))

/-- After bounding the two tails at scale √r, the fixed-order asymptotics
can be passed to the full angular series by first choosing M, then r. -/
theorem uniform_radial_asymptotic_of_truncations {Θ : Type*}
    (U P : ℝ → Θ → ℂ) (u p : ℕ → ℝ → Θ → ℂ)
    (tail : ℕ → ℝ) (ht : Tendsto tail atTop (𝓝 0))
    (hu : ∀ M, ∀ᶠ r in atTop, ∀ θ, ‖U r θ - u M r θ‖ ≤ tail M)
    (hp : ∀ M, ∀ᶠ r in atTop, ∀ θ, ‖P r θ - p M r θ‖ ≤ tail M)
    (hfinite : ∀ M, ∀ ε > 0, ∀ᶠ r in atTop, ∀ θ, ‖u M r θ - p M r θ‖ < ε) :
    ∀ ε > 0, ∀ᶠ r in atTop, ∀ θ, ‖U r θ - P r θ‖ < ε := by
  intro ε hε
  obtain ⟨M, hM⟩ := (ht.eventually (gt_mem_nhds (show 0 < ε / 3 by positivity))).exists
  filter_upwards [hu M, hp M, hfinite M (ε / 3) (by positivity)] with r h₁ h₂ h₃
  intro θ
  have ha := dist_triangle (U r θ) (u M r θ) (P r θ)
  have hb := dist_triangle (u M r θ) (p M r θ) (P r θ)
  simp only [dist_eq_norm] at ha hb
  rw [norm_sub_rev (p M r θ)] at hb
  linarith [h₁ θ, h₂ θ, h₃ θ]

end CriticalPoint
