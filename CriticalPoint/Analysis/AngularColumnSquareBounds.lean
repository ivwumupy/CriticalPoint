module

public import CriticalPoint.Analysis.AngularCoefficientRecovery
public import CriticalPoint.Analysis.HankelColumnBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! The radius choices and coefficient recombination in Propositions 7.7 and 7.10. -/

public section
open Finset Real

namespace CriticalPoint

/-- Recover a uniform square-sum estimate for the coefficients from the same
estimate on the finitely many quadratic columns in Proposition 7.4. -/
theorem coefficient_sq_bound_of_columns (c : ℤ → ℂ) {n : ℕ}
    (j : Fin n → ℤ) (η : Fin n → ℂ)
    (hrec : ∀ m, c m = ∑ i, η i * angularProductColumn c (j i) m)
    (allowed : ℝ → Finset ℤ → Prop) (w : ℝ → ℝ)
    (hcol : ∀ i, ∃ B : ℝ, 0 ≤ B ∧ ∀ M T, allowed M T →
      ∑ m ∈ T, ‖angularProductColumn c (j i) m‖ ^ 2 ≤ B * w M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M T, allowed M T → ∑ m ∈ T, ‖c m‖ ^ 2 ≤ C * w M := by
  choose B hB hb using hcol
  let e := ∑ i, ‖η i‖ ^ 2
  have he : 0 ≤ e := by dsimp [e]; positivity
  refine ⟨e * ∑ i, B i, mul_nonneg he (sum_nonneg fun i _ ↦ hB i), ?_⟩
  intro M T hT
  have hpt (m : ℤ) : ‖c m‖ ^ 2 ≤ e * ∑ i, ‖angularProductColumn c (j i) m‖ ^ 2 := by
    have h₁ := norm_sum_le univ (fun i ↦ η i * angularProductColumn c (j i) m)
    rw [← hrec m] at h₁
    simp only [norm_mul] at h₁
    have h₂ := Real.sum_mul_le_sqrt_mul_sqrt univ (fun i ↦ ‖η i‖)
      (fun i ↦ ‖angularProductColumn c (j i) m‖)
    have h := pow_le_pow_left₀ (norm_nonneg _) (h₁.trans h₂) 2
    rwa [mul_pow, Real.sq_sqrt he, Real.sq_sqrt (sum_nonneg fun i _ ↦ sq_nonneg _)] at h
  calc
    _ ≤ ∑ m ∈ T, e * ∑ i, ‖angularProductColumn c (j i) m‖ ^ 2 :=
      sum_le_sum fun m _ ↦ hpt m
    _ = e * ∑ i, ∑ m ∈ T, ‖angularProductColumn c (j i) m‖ ^ 2 := by
      rw [← mul_sum, sum_comm]
    _ ≤ e * ∑ i, B i * w M :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ hb i M T hT) he
    _ = _ := by rw [← sum_mul, mul_assoc]

/-- Proposition 7.7 uses the interior estimates up to radius `M^10`. -/
theorem column_sq_growth_at_radial_split (H : ℤ → ℂ) (ε A B : ℝ)
    (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (hsplit : ∀ M R : ℝ, 1 ≤ M → 1 ≤ R → ∀ T : Finset ℤ,
      (∀ m ∈ T, |(m:ℝ)| ≤ M) →
      ∑ m ∈ T, ‖H m‖ ^ 2 ≤ A * R ^ (ε/10) + B * M ^ 5 * R ^ (-(1/2):ℝ)) :
    ∀ M : ℝ, 1 ≤ M → ∀ T : Finset ℤ, (∀ m ∈ T, |(m:ℝ)| ≤ M) →
      ∑ m ∈ T, ‖H m‖ ^ 2 ≤ (A+B) * M ^ ε := by
  intro M hM T hT
  have hM₀ := zero_lt_one.trans_le hM
  have h := hsplit M (M^(10:ℝ)) hM (Real.one_le_rpow hM (by norm_num)) T hT
  rw [← Real.rpow_mul hM₀.le, ← Real.rpow_mul hM₀.le,
    show (10:ℝ) * (ε/10) = ε by ring, show (10:ℝ) * -(1/2) = -5 by norm_num,
    Real.rpow_neg hM₀.le, Real.rpow_ofNat, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one] at h
  rw [add_mul]
  exact h.trans (add_le_add_right (le_mul_of_one_le_right hB (Real.one_le_rpow hM hε)) _)

/-- Proposition 7.10 uses the interior estimates up to radius `M/8`.
The factors from rescaling both estimates are independent of `M`. -/
theorem column_sq_tail_at_radial_split (H : ℤ → ℂ) (ε A B N : ℝ)
    (hsplit : ∀ M : ℝ, N ≤ M → ∀ T : Finset ℤ, (∀ m ∈ T, M < |(m:ℝ)|) →
      ∑ m ∈ T, ‖H m‖ ^ 2 ≤
        A * (M/8) ^ (2+2*ε) / M ^ 4 + B * (M/8) ^ (-2+2*ε)) :
    ∀ M : ℝ, 0 < M → N ≤ M → ∀ T : Finset ℤ, (∀ m ∈ T, M < |(m:ℝ)|) →
      ∑ m ∈ T, ‖H m‖ ^ 2 ≤
        (A / (8:ℝ)^(2+2*ε) + B / (8:ℝ)^(-2+2*ε)) * M ^ (-2+2*ε) := by
  intro M hM hN T hT
  apply (hsplit M hN T hT).trans_eq
  rw [Real.div_rpow hM.le (by norm_num), Real.div_rpow hM.le (by norm_num)]
  have he : M ^ (2+2*ε) = M ^ (-2+2*ε) * M ^ (4:ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hM]
    congr 1
    push_cast
    ring
  rw [he]
  field_simp

/-- Enlarge the tail constant to cover cutoffs below `N` by accounting for the
finitely many omitted integer modes. -/
theorem extend_column_sq_tail (H : ℤ → ℂ) {N : ℕ} (hN : 1 ≤ N) {p B : ℝ}
    (hp : p ≤ 0) (hB : 0 ≤ B)
    (hb : ∀ M : ℝ, N ≤ M → ∀ T : Finset ℤ, (∀ m ∈ T, M < |(m:ℝ)|) →
      ∑ m ∈ T, ‖H m‖ ^ 2 ≤ B * M ^ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℝ, 1 ≤ M → ∀ T : Finset ℤ, (∀ m ∈ T, M < |(m:ℝ)|) →
      ∑ m ∈ T, ‖H m‖ ^ 2 ≤ C * M ^ p := by
  classical
  let S := Icc (-(N:ℤ)) N
  let L := ∑ m ∈ S, ‖H m‖ ^ 2
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hN₀ : 0 < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  let C := B + L / (N:ℝ)^p
  have hBC : B ≤ C := le_add_of_nonneg_right (div_nonneg hL (Real.rpow_nonneg hN₀.le _))
  refine ⟨C,hB.trans hBC,?_⟩
  intro M hM T hT
  have hM₀ := zero_lt_one.trans_le hM
  by_cases h : (N:ℝ) ≤ M
  · exact (hb M h T hT).trans (mul_le_mul_of_nonneg_right hBC (Real.rpow_nonneg hM₀.le _))
  let small := T.filter (fun m : ℤ ↦ |(m:ℝ)| ≤ N)
  let large := T.filter (fun m : ℤ ↦ ¬ |(m:ℝ)| ≤ N)
  have hs : small ⊆ S := by
    intro m hm
    have h := abs_le.mp ((mem_filter.mp hm).2 : |(m:ℝ)| ≤ N)
    exact mem_Icc.mpr ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  have h₁ := sum_le_sum_of_subset_of_nonneg hs (fun m _ _ ↦ sq_nonneg ‖H m‖)
  have h₂ := hb N le_rfl large (fun m hm ↦ lt_of_not_ge (mem_filter.mp hm).2)
  have hsplit := sum_filter_add_sum_filter_not T (fun m : ℤ ↦ |(m:ℝ)| ≤ N) (fun m ↦ ‖H m‖^2)
  have hpow : (N:ℝ)^p ≤ M^p := Real.rpow_le_rpow_of_nonpos hM₀ (le_of_not_ge h) hp
  calc
    _ ≤ L + B * (N:ℝ)^p := hsplit ▸ add_le_add h₁ h₂
    _ = C * (N:ℝ)^p := by dsimp [C]; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (hB.trans hBC)

open MeasureTheory Set

/-- The two integral estimates of Proposition 7.10 imply the full coefficient
tail once the recovery identity (7.5) is available. The kernel constants
and the frequency threshold may depend on the selected recovery column. -/
theorem coefficient_sq_tail_of_hankel_bounds (c : ℤ → ℂ) {n : ℕ}
    (j : Fin n → ℤ) (η : Fin n → ℂ)
    (hrec : ∀ m, c m = ∑ i, η i * angularProductColumn c (j i) m)
    (D Z : Fin n → ℤ → ℝ → ℂ)
    (hrep : ∀ i m, angularProductColumn c (j i) m =
      2 * ∫ r, D i m r * Z i m r ∂hankelMeasure)
    (hD : ∀ i m, MemLp (D i m) 2 hankelMeasure)
    (hZ : ∀ i m, MemLp (Z i m) 2 hankelMeasure)
    (ε : ℝ) (hε : ε ≤ 1)
    (hk : ∀ i, ∃ (N : ℕ) (A A' : ℝ), 8 ≤ N ∧ 0 ≤ A ∧ 0 ≤ A' ∧
      (∀ M : ℝ, N ≤ M → ∀ m : ℤ, M < |(m:ℝ)| →
        (∫ r in Ioc 0 (M/8), ‖Z i m r‖^2 ∂hankelMeasure) ≤ A * (M/8)^2 / M^4) ∧
      ∀ R : ℝ, 1 ≤ R → ∀ m, (∫ r in (Ioc 0 R)ᶜ, ‖Z i m r‖^2 ∂hankelMeasure) ≤ A')
    (he : ∀ i, ∃ B B' : ℝ, 0 ≤ B ∧ 0 ≤ B' ∧ ∀ R : ℝ, 1 ≤ R → ∀ T : Finset ℤ,
      (∫ r in Ioc 0 R, ∑ m ∈ T, ‖D i m r‖^2 ∂hankelMeasure) ≤ B * R ^ (2*ε) ∧
      (∫ r in (Ioc 0 R)ᶜ, ∑ m ∈ T, ‖D i m r‖^2 ∂hankelMeasure) ≤ B' * R ^ (-2+2*ε)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℝ, 1 ≤ M → ∀ T : Finset ℤ, (∀ m ∈ T, M < |(m:ℝ)|) →
      ∑ m ∈ T, ‖c m‖^2 ≤ C * M^(-2+2*ε) := by
  let P (M : ℝ) (T : Finset ℤ) := 1 ≤ M ∧ ∀ m ∈ T, M < |(m:ℝ)|
  suffices hc : ∃ C : ℝ, 0 ≤ C ∧ ∀ M T, P M T → ∑ m ∈ T, ‖c m‖ ^ 2 ≤ C * M ^ (-2+2*ε) by
    obtain ⟨C,h₁,h₂⟩ := hc
    exact ⟨C,h₁,fun M hm T hT ↦ h₂ M T ⟨hm,hT⟩⟩
  apply coefficient_sq_bound_of_columns c j η hrec P (fun M ↦ M^(-2+2*ε))
  intro i
  obtain ⟨N,A,A',hN,hA,hA',hin,hout⟩ := hk i
  obtain ⟨B,B',hB,hB',hDb⟩ := he i
  let F := angularProductColumn c (j i)
  have hsplit (M : ℝ) (hm : N ≤ M) (T : Finset ℤ) (hT : ∀ m ∈ T, M < |(m:ℝ)|) :
      ∑ m ∈ T, ‖F m‖^2 ≤ (8*A*B) * (M/8)^(2+2*ε) / M^4 +
        (8*A'*B') * (M/8)^(-2+2*ε) := by
    have h₈ : (8 : ℝ) ≤ N := by exact_mod_cast hN
    have hR : 1 ≤ M/8 := by linarith
    obtain ⟨h₁,h₂⟩ := hDb (M/8) hR T
    have h := sum_sq_hankel_columns_le T F (D i) (Z i) (fun m _ ↦ hrep i m)
      (Ioc 0 (M/8)) measurableSet_Ioc (fun m _ ↦ hD i m) (fun m _ ↦ hZ i m)
      (fun m ht ↦ hin M hm m (hT m ht)) (fun m _ ↦ hout _ hR m)
      (by positivity) hA' h₁ h₂
    apply h.trans_eq
    rw [Real.rpow_add (by linarith : 0 < M/8) 2 (2*ε), Real.rpow_two]
    ring
  have hraw := column_sq_tail_at_radial_split F ε _ _ N hsplit
  obtain ⟨C,hC,h⟩ := extend_column_sq_tail F (N := N) (by omega) (p := -2+2*ε)
    (by linarith) (by positivity : 0 ≤ (8*A*B) / (8:ℝ)^(2+2*ε) + (8*A'*B') / (8:ℝ)^(-2+2*ε))
    (fun M hm ↦ hraw M (lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < N)) hm) hm)
  exact ⟨C,hC,fun M T hT ↦ h M hT.1 T hT.2⟩

end CriticalPoint
