module

public import CriticalPoint.Analysis.EnergySublevelGradient
public import CriticalPoint.Analysis.BesselSquareMoments
public import CriticalPoint.Analysis.BesselTurningPointBound
import Mathlib.Tactic

/-! The disk energy and exterior Dirichlet estimates of Gu–Yau, §7.3. -/

public section
noncomputable section
open Complex Finset MeasureTheory Set

namespace CriticalPoint

/-- The split into (7.9) and (7.10), with cutoff (M=R^2). The kernel
weights are the radial integrals in the Parseval formula for the energy. -/
theorem bessel_disk_energy_sum_le (c : ℤ → ℂ) (w : ℤ → ℝ)
    {R δ A B D : ℝ} (hR : 1 ≤ R) (hδ' : δ ≤ 2)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hhead : ∀ M : ℝ, 1 ≤ M → ∀ T : Finset ℤ, (∀ m ∈ T, |(m : ℝ)| ≤ M) →
      ∑ m ∈ T, ‖c m‖^2 ≤ A * M^δ)
    (hw : ∀ m, 0 ≤ w m ∧ w m ≤ B * R)
    (hmoment : ∀ T : Finset ℤ, ∑ m ∈ T, (m : ℝ)^2 * w m ≤ D * R^4)
    (T : Finset ℤ) :
    ∑ m ∈ T, ‖c m‖^2 * w m ≤ (A*B + A*D) * R^(1+2*δ) := by
  classical
  let M := R^(2:ℝ)
  have hR₀ := zero_lt_one.trans_le hR
  have hM : 1 ≤ M := Real.one_le_rpow hR (by norm_num)
  have hM₀ := zero_lt_one.trans_le hM
  let S := T.filter (fun m : ℤ ↦ |(m:ℝ)| ≤ M)
  let L := T.filter (fun m : ℤ ↦ ¬ |(m:ℝ)| ≤ M)
  have hs : ∑ m ∈ S, ‖c m‖^2 * w m ≤ (A * M^δ) * (B * R) := calc
    _ ≤ ∑ m ∈ S, ‖c m‖^2 * (B * R) := sum_le_sum fun m _ ↦
      mul_le_mul_of_nonneg_left (hw m).2 (sq_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (hhead M hM S (fun _ hm ↦ (mem_filter.mp hm).2))
        (mul_nonneg hB hR₀.le)
  have hl (m : ℤ) (hm : m ∈ L) : ‖c m‖^2 ≤ A * M^(δ-2) * (m:ℝ)^2 := by
    have ht : M < |(m:ℝ)| := lt_of_not_ge (mem_filter.mp hm).2
    have hp := hM₀.trans ht
    have hsingle := hhead |(m:ℝ)| (hM.trans ht.le) {m} (by simp)
    simp only [sum_singleton] at hsingle
    have hpow := Real.rpow_le_rpow_of_nonpos hM₀ ht.le (sub_nonpos.mpr hδ')
    calc
      _ ≤ A * |(m:ℝ)|^δ := hsingle
      _ = A * |(m:ℝ)|^(δ-2) * (m:ℝ)^2 := by
        rw [← sq_abs (m:ℝ), ← Real.rpow_two, mul_assoc, ← Real.rpow_add hp]
        ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hA) (sq_nonneg _)
  have hl' : ∑ m ∈ L, ‖c m‖^2 * w m ≤ A * M^(δ-2) * (D * R^4) := calc
    _ ≤ ∑ m ∈ L, A * M^(δ-2) * ((m:ℝ)^2 * w m) := sum_le_sum fun m hm ↦ by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hl m hm) (hw m).1
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hmoment L) (by positivity)
  have ht := sum_filter_add_sum_filter_not T (fun m : ℤ ↦ |(m:ℝ)| ≤ M)
    (fun m ↦ ‖c m‖^2 * w m)
  have hpower : M^(δ-2) * R^(4:ℕ) = R^(2*δ) := by
    rw [show M = R^(2:ℝ) from rfl, ← Real.rpow_mul hR₀.le, ← Real.rpow_natCast,
      ← Real.rpow_add hR₀]
    congr 1
    push_cast
    ring
  have hmpower : M^δ = R^(2*δ) := (Real.rpow_mul hR₀.le ..).symm
  have h₁ := add_le_add hs hl'
  rw [← ht]
  apply h₁.trans
  rw [hmpower, Real.rpow_add hR₀, Real.rpow_one]
  calc
    _ = A*B*(R*R^(2*δ)) + A*D*(M^(δ-2)*R^4) := by ring
    _ ≤ _ := by
      rw [hpower, add_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left (Real.rpow_nonneg hR₀.le _) hR) (mul_nonneg hA hD)) _

private def radialWeight (m : ℤ) (R : ℝ) : ℝ :=
  ∫ r in 0..R, r * ‖besselJ m r‖^2

private theorem contRadial (m : ℤ) : Continuous (fun r : ℝ ↦ r * ‖besselJ m r‖^2) :=
  continuous_id.mul ((((continuous_iff_continuousAt.mpr fun z ↦
    (analyticAt_besselJ_int m z).continuousAt).comp Complex.continuous_ofReal).norm).pow 2)

/-- The three radial weights obtained from the value and both first derivatives
in the polar Parseval identity for the planar Helmholtz energy. -/
def besselDiskEnergyWeight (m : ℤ) (R : ℝ) : ℝ :=
  radialWeight m R + (radialWeight (m-1) R + radialWeight (m+1) R)/2

theorem besselDiskEnergyWeight_eq (m : ℤ) (R : ℝ) :
    besselDiskEnergyWeight m R = ∫ r in 0..R, r *
      (‖besselJ m r‖^2 + (‖besselJ (m-1:ℤ) r‖^2 + ‖besselJ (m+1:ℤ) r‖^2)/2) := by
  simp only [mul_add, ← mul_div_assoc, besselDiskEnergyWeight, radialWeight]
  have hi : IntervalIntegrable (fun r : ℝ ↦
      (r * ‖besselJ (m-1:ℤ) r‖^2 + r * ‖besselJ (m+1:ℤ) r‖^2)/2) volume 0 R :=
    ((((contRadial (m-1)).add (contRadial (m+1))).intervalIntegrable ..).div_const 2)
  rw [intervalIntegral.integral_add ((contRadial m).intervalIntegrable ..) hi,
    intervalIntegral.integral_div, intervalIntegral.integral_add
    ((contRadial (m-1)).intervalIntegrable ..) ((contRadial (m+1)).intervalIntegrable ..)]

private theorem shiftedMoment (q : ℤ) (hq : (q:ℝ)^2 ≤ 1) (S : Finset ℤ) (r : ℝ) :
    ∑ m ∈ S, (m:ℝ)^2 * ‖besselJ (m+q:ℤ) r‖^2 ≤ r^2 + 2 := by
  let e : ℤ ↪ ℤ := (Equiv.addRight q).toEmbedding
  have h₂ := hasSum_besselJ_second_moment r
  have hb := (h₂.summable.sum_le_tsum (S.map e) (fun _ _ ↦ by positivity)).trans_eq h₂.tsum_eq
  have h₀ := sum_besselJ_norm_sq_le_one r (S.map e)
  rw [sum_map] at hb h₀
  change ∑ m ∈ S, ((m+q:ℤ):ℝ)^2 * ‖besselJ (m+q:ℤ) r‖^2 ≤ _ at hb
  change ∑ m ∈ S, ‖besselJ (m+q:ℤ) r‖^2 ≤ _ at h₀
  calc
    _ ≤ ∑ m ∈ S, (2 * (((m+q:ℤ):ℝ)^2 * ‖besselJ (m+q:ℤ) r‖^2) + 2 * ‖besselJ (m+q:ℤ) r‖^2) :=
      sum_le_sum fun m _ ↦ by
        rw [← mul_assoc, ← add_mul]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        push_cast
        nlinarith [sq_nonneg ((m:ℝ) + 2*q)]
    _ ≤ _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]; linarith

private theorem radialShiftedMoment (q : ℤ) (hq : (q:ℝ)^2 ≤ 1) (S : Finset ℤ)
    {R : ℝ} (hR : 1 ≤ R) : ∑ m ∈ S, (m:ℝ)^2 * radialWeight (m+q) R ≤ 3 * R^4 := by
  have hR₀ : 0 ≤ R := by linarith
  let f (m : ℤ) (r : ℝ) := (m:ℝ)^2 * (r * ‖besselJ (m+q:ℤ) r‖^2)
  have hf (m : ℤ) : Continuous (f m) := continuous_const.mul (contRadial _)
  calc
    _ = ∫ r in 0..R, ∑ m ∈ S, f m r := by
      rw [intervalIntegral.integral_finsetSum (fun m _ ↦ (hf m).intervalIntegrable ..)]
      simp only [f, radialWeight, intervalIntegral.integral_const_mul]
    _ ≤ ∫ _ in 0..R, R * (R^2+2) := by
      apply intervalIntegral.integral_mono_on hR₀
        ((continuous_finsetSum _ fun m _ ↦ hf m).intervalIntegrable ..)
        (continuous_const.intervalIntegrable ..)
      intro r hr
      have hmul := mul_le_mul_of_nonneg_left (shiftedMoment q hq S r) hr.1
      have heq : (∑ m ∈ S, f m r) = r * ∑ m ∈ S, (m:ℝ)^2 * ‖besselJ (m+q:ℤ) r‖^2 := by
        rw [mul_sum]
        apply sum_congr rfl
        intro m _
        dsimp [f]
        ring
      rw [heq]
      exact hmul.trans (mul_le_mul hr.2 (by nlinarith [sq_le_sq₀ hr.1 hR₀ |>.mpr hr.2])
        (by positivity) hR₀)
    _ ≤ _ := by
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      nlinarith [show 1 ≤ R^2 by nlinarith, mul_self_nonneg (R^2-1)]

/-- The mode sum on the right of the disk Parseval formula satisfies (7.8)
as soon as the head estimate of Proposition 7.7 is available. -/
theorem bessel_disk_energy_of_coefficient_heads (c : ℤ → ℂ) {δ A : ℝ} (hδ : δ ≤ 2)
    (hA : 0 ≤ A)
    (hhead : ∀ M : ℝ, 1 ≤ M → ∀ T : Finset ℤ, (∀ m ∈ T, |(m:ℝ)| ≤ M) →
      ∑ m ∈ T, ‖c m‖^2 ≤ A * M^δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ T : Finset ℤ,
      ∑ m ∈ T, ‖c m‖^2 * besselDiskEnergyWeight m R ≤ C * R^(1+2*δ) := by
  obtain ⟨B,hB,hb⟩ := besselJ_radial_square_integral_le
  refine ⟨A*(2*B)+A*6, by positivity, fun R hR T ↦ ?_⟩
  have hR₀ : 0 ≤ R := by linarith
  have hp (m : ℤ) : 0 ≤ radialWeight m R :=
    intervalIntegral.integral_nonneg hR₀ (fun x hx ↦ mul_nonneg hx.1 (sq_nonneg _))
  have hlin (m : ℤ) : radialWeight m R ≤ B*R := hb m R hR₀
  apply bessel_disk_energy_sum_le c _ hR hδ hA (mul_nonneg (by norm_num) hB)
    (by norm_num : (0:ℝ) ≤ 6) hhead
  · intro m
    dsimp only [besselDiskEnergyWeight]
    exact ⟨by linarith [hp m, hp (m-1), hp (m+1)],
      by linarith [hlin m, hlin (m-1), hlin (m+1)]⟩
  · intro S
    have h₀ := radialShiftedMoment 0 (by norm_num) S hR
    have h₁ := radialShiftedMoment (-1) (by norm_num) S hR
    have h₂ := radialShiftedMoment 1 (by norm_num) S hR
    simp only [add_zero] at h₀
    simp only [← sub_eq_add_neg] at h₁
    simp only [besselDiskEnergyWeight, mul_add, ← mul_div_assoc, sum_add_distrib,
      ← sum_div]
    linarith

/-- Corollary 7.9. Apply (7.1) to the sublevel set containing the exterior. -/
theorem exterior_energy_gradient_decay {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasureSpace X] {E : X → ℝ} {K C ε : ℝ}
    (hC : 0 < C) (hε : ε ≤ 1)
    (hdec : ∀ x, E x ≤ C * (1 + ‖x‖)^(-1+ε))
    (hsub : ∀ b > 0, IntegrableOn (fun x ↦ ‖fderiv ℝ E x‖^2) {x | E x ≤ b} ∧
      (∫ x in {x | E x ≤ b}, ‖fderiv ℝ E x‖^2) ≤ K * (b^2/2))
    {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun x ↦ ‖fderiv ℝ E x‖^2) {x | R < ‖x‖} ∧
      (∫ x in {x | R < ‖x‖}, ‖fderiv ℝ E x‖^2) ≤ K * C^2 / 2 * R^(-2+2*ε) := by
  let b := C * R^(-1+ε)
  have hb : 0 < b := mul_pos hC (Real.rpow_pos_of_pos hR _)
  obtain ⟨hi, hI⟩ := hsub b hb
  have hset : {x : X | R < ‖x‖} ⊆ {x | E x ≤ b} := by
    intro x hx
    have hx' : R < ‖x‖ := hx
    exact (hdec x).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hR (by linarith) (by linarith)) hC.le)
  refine ⟨hi.mono_set hset, (setIntegral_mono_set hi
    (.of_forall fun _ ↦ sq_nonneg _) (.of_forall hset)).trans (hI.trans_eq ?_)⟩
  dsimp [b]
  rw [mul_pow, ← Real.rpow_two (R^_), ← Real.rpow_mul hR.le,
    show (-1+ε)*2 = -2+2*ε by ring]
  ring

end CriticalPoint
