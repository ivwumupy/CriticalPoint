module

public import CriticalPoint.Analysis.DilationLocalBounds
import Mathlib.Tactic

/-! The square Sobolev–Poincaré estimate at the exponents used in §6.2. -/

public section
open MeasureTheory Set Metric Filter
open scoped ENNReal ContDiff Topology

namespace CriticalPoint

private theorem lpNorm_two_sqroot {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ) :
    lpNorm f 2 μ = √(∫ x, f x ^ 2 ∂μ) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf]
  simp [Real.sqrt_eq_rpow, Real.norm_eq_abs, sq_abs]

private theorem lpNorm_power {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ) {n : ℕ} (hn : 0 < n) (p : ℝ≥0∞) :
    lpNorm (fun x ↦ f x ^ n) p μ = (lpNorm f (p * n) μ) ^ n := by
  have H := congrArg ENNReal.toReal (eLpNorm_norm_rpow (p := p) f hf
    (by exact_mod_cast hn : 0 < (n : ℝ)))
  change lpNorm (f ^ n) p μ = _
  rw [← lpNorm_norm (hf.pow n) p]
  simpa only [Real.rpow_natCast, ENNReal.ofReal_natCast, ← ENNReal.toReal_rpow,
    toReal_eLpNorm, Pi.pow_apply, norm_pow] using H

private theorem integral_product_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u v : α → ℝ} (hu : MemLp u 3 μ) (hv : MemLp v (3/2) μ) :
    (∫ x, ‖u x‖ * ‖v x‖ ∂μ) ≤ lpNorm u 3 μ * lpNorm v (3/2) μ := by
  have hh : Real.HolderConjugate 3 (3/2) := ⟨by norm_num, by norm_num, by norm_num⟩
  have h := integral_mul_norm_le_Lp_mul_Lq hh (f := u) (g := v)
    (by norm_num; exact hu) (by norm_num [ENNReal.ofReal_div_of_pos]; exact hv)
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hu.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by finiteness) hv.aestronglyMeasurable]
  norm_num [one_div] at h ⊢
  exact h

private theorem smaller_exponent {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → E} {p q : ℝ≥0∞} (hp : 0 < p) (hq : q ≠ ⊤)
    (hpq : p ≤ q) (hf : MemLp f q μ) :
    lpNorm f p μ ≤ lpNorm f q μ * μ.real univ ^ (1 / p.toReal - 1 / q.toReal) := by
  have he := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq hf.aestronglyMeasurable
  have hr : 0 ≤ 1 / p.toReal - 1 / q.toReal := by
    apply sub_nonneg.mpr (one_div_le_one_div_of_le _ (ENNReal.toReal_mono hq hpq))
    exact ENNReal.toReal_pos hp.ne' (ne_top_of_le_ne_top hq hpq)
  simpa only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, Measure.real, toReal_eLpNorm] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top hf.ne
      (ENNReal.rpow_ne_top_of_nonneg hr (measure_ne_top μ univ))) he

/-- On an enclosing square the centered sixth norm is controlled by the
three-halves norm of the differential. Apply the endpoint inequality to the
cube of the centered function and use Hölder on the derivative and the mean. -/
theorem exists_enclosing_square_sobolev_three_halves (r : ℝ) (hr : 0 < r) :
    ∃ (K : Set Plane) (S : ℝ), IsCompact K ∧ ball 0 r ⊆ K ∧ 0 < S ∧
      ∀ (f : Plane → ℝ), ContDiff ℝ ∞ f →
        lpNorm (fun x ↦ f x - ⨍ y in K, f y) 6 (volume.restrict K) ≤
          S * lpNorm (fderiv ℝ f) (3/2) (volume.restrict K) := by
  obtain ⟨K, S, hK, hball, hS, hsob⟩ := exists_enclosing_square_sobolev r hr
  let μ : Measure Plane := volume.restrict K
  let : IsFiniteMeasure μ := ⟨by simpa [μ] using hK.measure_lt_top⟩
  let V := μ.real univ
  let c := V⁻¹ * V^(2:ℝ)⁻¹ * V^(1/6:ℝ) * S * V^(1/3:ℝ)
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hc : 0 ≤ c := by dsimp [c]; positivity
  refine ⟨K, c + 3*S, hK, hball, by positivity, ?_⟩
  intro f hf
  let v := fun x ↦ f x - ⨍ y in K, f y
  let L := lpNorm v 6 μ
  let G := fun x ↦ ‖fderiv ℝ f x‖
  let N := lpNorm G (3/2) μ
  let t := fun x ↦ v x ^ 3
  let m := ⨍ x, t x ∂μ
  have hv : ContDiff ℝ ∞ v := hf.sub contDiff_const
  have hG : Continuous G := (hf.continuous_fderiv (by simp)).norm
  have ht : ContDiff ℝ ∞ t := hv.pow 3
  have hm {a : Plane → ℝ} (ha : Continuous a) (p : ℝ≥0∞) :
      MemLp a p μ := by
    obtain ⟨b,hb⟩ := hK.exists_bound_of_continuousOn ha.continuousOn
    exact MemLp.of_bound ha.aestronglyMeasurable b ((ae_restrict_mem hK.measurableSet).mono hb)
  have hp₁ : (1:ℝ≥0∞) ≤ 3 / 2 := by
    apply (ENNReal.le_div_iff_mul_le (by left; norm_num) (by left; norm_num)).mpr
    norm_num
  have hp₂ : (3/2:ℝ≥0∞) ≤ 2 := by
    apply (ENNReal.div_le_iff_le_mul (by left; norm_num) (by left; norm_num)).mpr
    norm_num
  have hGN : (∫ x, G x ∂μ) ≤ N * V^(1/3:ℝ) := by
    have h := smaller_exponent one_pos (by finiteness) hp₁ (hm hG _)
    rw [lpNorm_one_eq_integral_norm hG.aestronglyMeasurable] at h
    norm_num [G, N, V] at h ⊢
    exact h
  have hv₂ : lpNorm v 2 μ ≤ S * (∫ x, G x ∂μ) := by
    rw [lpNorm_two_sqroot hv.continuous.aestronglyMeasurable]
    exact hsob f univ isOpen_univ (subset_univ _) hf.contDiffOn
  have hlow : lpNorm v (3/2) μ ≤ (S * V^(1/3:ℝ) * V^(1/6:ℝ)) * N := by
    have h := smaller_exponent (by positivity) (by norm_num) hp₂ (hm hv.continuous _)
    norm_num at h
    calc
      _ ≤ _ := h
      _ ≤ (S * (N * V^(1/3:ℝ))) * V^(1/6:ℝ) :=
        mul_le_mul_of_nonneg_right (hv₂.trans (mul_le_mul_of_nonneg_left hGN hS.le)) (by positivity)
      _ = _ := by ring
  have hvpow : lpNorm (fun x ↦ v x ^ 2) 3 μ = L^2 := by
    convert lpNorm_power (μ := μ) (f := v) hv.continuous.aestronglyMeasurable (by norm_num : 0 < 2) 3 using 1
    norm_num [L]
  have hpG := integral_product_le (hm (hv.continuous.pow 2) 3) (hm hG (3/2))
  have hpV := integral_product_le (hm (hv.continuous.pow 2) 3) (hm hv.continuous (3/2))
  change lpNorm (v^2) 3 μ = L^2 at hvpow
  rw [hvpow] at hpG hpV
  have hcen : lpNorm (fun x ↦ t x - m) 2 μ ≤ (3 * S) * L^2 * N := by
    rw [lpNorm_two_sqroot (f := fun x ↦ t x - m) (ht.continuous.sub continuous_const).aestronglyMeasurable]
    apply (hsob t univ isOpen_univ (subset_univ _) ht.contDiffOn).trans
    have hD (x : Plane) : ‖fderiv ℝ t x‖ = 3 * (‖v x ^ 2‖ * ‖G x‖) := by
      change ‖fderiv ℝ (fun x ↦ v x ^ 3) x‖ = _
      rw [fderiv_fun_pow 3 (hv.differentiable (by simp) x), norm_smul]
      simp [v, G, fderiv_sub_const, mul_left_comm, mul_comm]
    simp_rw [hD, integral_const_mul]
    change S * (3 * _) ≤ _
    have := mul_le_mul_of_nonneg_left hpG (show 0 ≤ S*3 by positivity)
    simpa [N, mul_assoc, mul_left_comm, mul_comm] using this
  have hmean : ‖m‖ ≤ V⁻¹ * (L^2 * lpNorm v (3/2) μ) := by
    rw [show m = V⁻¹ * ∫ x, t x ∂μ by simp [m,V,average_eq, smul_eq_mul], norm_mul,
      Real.norm_of_nonneg (inv_nonneg.mpr hV)]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hV)
    apply (norm_integral_le_integral_norm t).trans
    simpa only [t, Pi.pow_apply, pow_succ (v _) 2, norm_mul] using hpV
  have hconst : lpNorm (fun _ : Plane ↦ m) 2 μ ≤ c * L^2 * N := by
    rw [lpNorm_const' (by norm_num) (by norm_num)]
    change ‖m‖ * V ^ (2:ℝ)⁻¹ ≤ _
    calc
      _ ≤ (V⁻¹ * (L^2 * ((S * V^(1/3:ℝ) * V^(1/6:ℝ)) * N))) * V^(2:ℝ)⁻¹ := by
        gcongr
        exact hmean.trans (by gcongr)
      _ = _ := by dsimp [c]; ring
  have htL : lpNorm t 2 μ = L^3 := by
    convert lpNorm_power (μ := μ) (f := v) hv.continuous.aestronglyMeasurable (by norm_num : 0 < 3) 2 using 1
    norm_num [t,L]
  have hsum := lpNorm_le_lpNorm_add_lpNorm_sub' (f := t) (memLp_const (μ := μ) m) (by norm_num : (1:ℝ≥0∞) ≤ 2)
  change lpNorm t 2 μ ≤ lpNorm (fun _ ↦ m) 2 μ + lpNorm (fun x ↦ t x - m) 2 μ at hsum
  rw [htL] at hsum
  have hN : 0 ≤ N := lpNorm_nonneg
  rw [← lpNorm_norm ((hf.continuous_fderiv (by simp)).aestronglyMeasurable) (3/2)]
  change L ≤ (c + 3*S) * N
  by_cases h : L = 0
  · rw [h]; positivity
  · apply (mul_le_mul_iff_right₀ (sq_pos_of_ne_zero h)).mp
    calc
      L^2 * L = L^3 := by ring
      _ ≤ _ := hsum.trans (add_le_add hconst hcen)
      _ = _ := by ring

end CriticalPoint
