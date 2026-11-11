module

public import CriticalPoint.Analysis.BesselAngularTail
public import CriticalPoint.Analysis.BesselGeneratingSeries
public import Mathlib.Analysis.Complex.Circle
import Mathlib.Tactic

/-! Uniform truncation of the Fourier–Bessel expansion at the scale of Proposition 7.11. -/

public section
open Complex Filter Finset
open scoped Topology

namespace CriticalPoint

/-- The high-frequency term in Cauchy–Schwarz tends to zero under the
square-tail bound in Proposition 7.10, with exponent `ε = 1/4`. -/
theorem eventually_small_high_modes (c : ℤ → ℂ) (C : ℝ)
    (hc : ∀ M : ℝ, 1 ≤ M → ∀ T : Finset ℤ, (∀ m ∈ T, M < |(m : ℝ)|) →
      ∑ m ∈ T, ‖c m‖ ^ 2 ≤ C * M ^ (-(3/2) : ℝ)) :
    ∀ ε > 0, ∀ᶠ r : ℝ in atTop, ∀ T : Finset ℤ,
      (∀ m ∈ T, r / 2 < |(m : ℝ)|) → √r * √(∑ m ∈ T, ‖c m‖ ^ 2) < ε := by
  intro ε hε
  have hlim : Tendsto (fun r : ℝ ↦ C * (2 : ℝ) ^ (3/2 : ℝ) * r ^ (-(1/2) : ℝ))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/2)).const_mul
      (C * (2 : ℝ) ^ (3/2 : ℝ))
  filter_upwards [eventually_ge_atTop (2:ℝ), hlim.eventually
    (gt_mem_nhds (sq_pos_of_pos hε))] with r hr hsmall
  intro T hT
  have h := hc (r/2) (by linarith) T hT
  have hr₀ : 0 < r := by linarith
  have hid : r * (C * (r/2) ^ (-(3/2):ℝ)) =
      C * (2:ℝ)^(3/2:ℝ) * r ^ (-(1/2):ℝ) := by
    rw [Real.div_rpow hr₀.le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
      div_inv_eq_mul, show -(1/2:ℝ) = 1 + -(3/2) by norm_num, Real.rpow_add hr₀,
      Real.rpow_one]
    ring
  have hsq := (mul_le_mul_of_nonneg_left h hr₀.le).trans_lt (hid ▸ hsmall)
  have hs : 0 ≤ ∑ m ∈ T, ‖c m‖ ^ 2 := by positivity
  apply lt_of_pow_lt_pow_left₀ 2 hε.le
  rwa [mul_pow, Real.sq_sqrt hr₀.le, Real.sq_sqrt hs]

/-- Uniform control of all omitted modes outside a symmetric finite interval. The
sub-turning-point bound and the square sum of Bessel modes enter separately. -/
theorem exists_interval_uniform_bessel_tail (c : ℤ → ℂ) (hc : Summable (fun m ↦ ‖c m‖))
    (U : ℝ → Circle → ℂ)
    (hU : ∀ r : ℝ, 0 < r → ∀ z : Circle,
      HasSum (fun m : ℤ ↦ c m * besselJ m r * (z : ℂ) ^ m) (U r z))
    (C : ℝ) (hC : 0 ≤ C)
    (hJ : ∀ᶠ r : ℝ in atTop, ∀ m : ℤ, |(m : ℝ)| ≤ r/2 → √r * ‖besselJ m r‖ ≤ C)
    (hSq : ∀ r : ℝ, ∀ S : Finset ℤ, ∑ m ∈ S, ‖besselJ m r‖ ^ 2 ≤ 1)
    (hhi : ∀ ε > 0, ∀ᶠ r : ℝ in atTop, ∀ T : Finset ℤ,
      (∀ m ∈ T, r/2 < |(m : ℝ)|) → √r * √(∑ m ∈ T, ‖c m‖ ^ 2) < ε) :
    ∀ ε > 0, ∃ F : Finset ℤ, (∀ m ∈ F, -m ∈ F) ∧
      (∀ T : Finset ℤ, Disjoint T F → ∑ m ∈ T, ‖c m‖ < ε) ∧
      ∀ᶠ r : ℝ in atTop, ∀ z : Circle, √r * ‖U r z -
        ∑ m ∈ F, c m * besselJ m r * (z : ℂ) ^ m‖ ≤ ε := by
  classical
  intro ε hε
  let δ := ε / (2 * (C+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδe : δ ≤ ε := by
    apply (div_le_iff₀ (by positivity : 0 < 2*(C+1))).mpr
    nlinarith [mul_nonneg hε.le hC]
  obtain ⟨S, hS⟩ := summable_iff_vanishing_norm.mp hc δ hδ
  let F := S ∪ S.image Neg.neg
  have hSF : S ⊆ F := subset_union_left
  have hTail (T : Finset ℤ) (hT : Disjoint T F) : ∑ m ∈ T, ‖c m‖ < δ := by
    simpa only [Real.norm_of_nonneg (sum_nonneg fun m _ ↦ norm_nonneg (c m))]
      using hS T (hT.mono_right hSF)
  refine ⟨F, ?_, fun T hT ↦ (hTail T hT).trans_le hδe, ?_⟩
  · intro m hm
    rcases mem_union.mp hm with h | h
    · exact mem_union_right _ (mem_image.mpr ⟨m, h, rfl⟩)
    · obtain ⟨n, hn, rfl⟩ := mem_image.mp h
      exact mem_union_left _ (by simpa using hn)
  filter_upwards [hJ, hhi (ε/2) (by positivity), eventually_gt_atTop (0:ℝ)] with r hj hi hr
  intro z
  let u (m : ℤ) := c m * besselJ m r * (z : ℂ)^m
  have hsum : Tendsto (fun A : Finset ℤ ↦ ∑ m ∈ A, u m) atTop (𝓝 (U r z)) := hU r hr z
  have hlim := hsum.sub_const (∑ m ∈ F, u m)
  apply le_of_tendsto ((hlim.norm).const_mul √r)
  filter_upwards [eventually_ge_atTop F] with A hA
  let T := A \ F
  let L := T.filter fun (m : ℤ) ↦ |(m:ℝ)| ≤ r/2
  let H := T.filter fun (m : ℤ) ↦ ¬ |(m:ℝ)| ≤ r/2
  have hdis : Disjoint T F := sdiff_disjoint
  have hlo := hTail L (hdis.mono_left (filter_subset ..))
  have hh := hi H (fun m hm ↦ lt_of_not_ge (mem_filter.mp hm).2)
  have hj₂ : √(∑ m ∈ H, ‖besselJ m r‖^2) ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (hSq r H)
  let θ := (z : ℂ).arg
  have hz (m : ℤ) : exp (↑((m : ℝ)*θ) * I) = (z : ℂ)^m := by
    rw [ofReal_mul, mul_assoc, ofReal_intCast, Complex.exp_int_mul]
    congr 1
    simpa only [z.norm_coe, ofReal_one, one_mul] using norm_mul_exp_arg_mul_I (z : ℂ)
  have ht := bessel_angular_tail_bound T c r θ C (fun m _ hm ↦ hj m hm)
  simp_rw [hz] at ht
  change √r * ‖∑ m ∈ T, u m‖ ≤ C * (∑ m ∈ L, ‖c m‖) +
    √r * (√(∑ m ∈ H, ‖c m‖^2) * √(∑ m ∈ H, ‖besselJ m r‖^2)) at ht
  have hsmall : C * δ ≤ ε/2 := by
    have heq : δ * (2*(C+1)) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith
  change √r * ‖(∑ m ∈ A, u m) - ∑ m ∈ F, u m‖ ≤ ε
  rw [← sum_sdiff_eq_sub hA]
  apply ht.trans
  have hb := mul_le_mul_of_nonneg_left hj₂
    (show 0 ≤ √r * √(∑ m ∈ H, ‖c m‖^2) by positivity)
  nlinarith only [hb, hh, (mul_le_mul_of_nonneg_left hlo.le hC).trans hsmall]

end CriticalPoint
