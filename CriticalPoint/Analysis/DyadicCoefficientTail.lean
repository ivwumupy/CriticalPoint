module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! The dyadic Cauchy–Schwarz estimate at the end of Proposition 7.10. -/

public section
open Finset Real
namespace CriticalPoint

private theorem shell_card_bound {r : ℝ} (hr : 1 ≤ r) (T : Finset ℤ)
    (hT : ∀ m ∈ T, |(m : ℝ)| ≤ 2*r) : (T.card : ℝ) ≤ 5*r := by
  let a := ⌊2*r⌋
  have ha : 0 ≤ a := Int.floor_nonneg.mpr (by linarith)
  have hsub : T ⊆ Icc (-a) a := by
    intro m hm
    have h := abs_le.mp (hT m hm)
    apply mem_Icc.mpr
    constructor
    · have : -m ≤ a := Int.le_floor.mpr (by push_cast; linarith)
      omega
    · exact Int.le_floor.mpr h.2
  have hb := card_le_card hsub
  rw [Int.card_Icc] at hb
  have hcast : (T.card : ℤ) ≤ a - -a + 1 := by omega
  have hreal : (T.card : ℝ) ≤ (a : ℝ) - -a + 1 := by exact_mod_cast hcast
  linarith [Int.floor_le (2*r)]

private theorem shell_norm_bound {E : Type*} [SeminormedAddCommGroup E] (c : ℤ → E)
    {C r ε : ℝ} (hC : 0 ≤ C) (hr : 1 ≤ r) (T : Finset ℤ)
    (hT : ∀ m ∈ T, |(m : ℝ)| ≤ 2*r)
    (hsq : ∑ m ∈ T, ‖c m‖^2 ≤ C * r^(-2+2*ε)) :
    ∑ m ∈ T, ‖c m‖ ≤ (√5 * √C) * r^(-1/2+ε) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt T (fun _ : ℤ ↦ (1 : ℝ)) (fun m ↦ ‖c m‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  have hrp : 0 < r := by linarith
  calc
    _ ≤ √(T.card : ℝ) * √(∑ m ∈ T, ‖c m‖^2) := h
    _ ≤ √(5*r) * √(C*r^(-2+2*ε)) := by
      gcongr
      exact shell_card_bound hr T hT
    _ = _ := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul hC, Real.sqrt_eq_rpow r,
        Real.sqrt_eq_rpow (r ^ _), ← Real.rpow_mul hrp.le]
      rw [show -1/2+ε = 1/2 + (-2+2*ε)*(1/2) by ring, Real.rpow_add hrp]
      ring

/-- The squared tail estimate of Proposition 7.10 gives its absolute tail
estimate on every finite subset, uniformly in the real cutoff. -/
theorem finite_angular_norm_tail_of_sq_tail {E : Type*} [SeminormedAddCommGroup E]
    (c : ℤ → E) {ε C : ℝ} (hε : ε < 1/2) (hC : 0 ≤ C)
    (htail : ∀ r : ℝ, 1 ≤ r → ∀ T : Finset ℤ, (∀ m ∈ T, r < |(m : ℝ)|) →
      ∑ m ∈ T, ‖c m‖^2 ≤ C * r^(-2+2*ε)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℝ, 1 ≤ r → ∀ T : Finset ℤ,
      (∀ m ∈ T, r < |(m : ℝ)|) → ∑ m ∈ T, ‖c m‖ ≤ K * r^(-1/2+ε) := by
  classical
  let a := -1/2+ε
  let q := (2 : ℝ)^a
  have hq : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by dsimp [a]; linarith)
  let A := √5 * √C
  let K := A / (1-q)
  have hK : 0 ≤ K := div_nonneg (by positivity) (sub_pos.mpr hq).le
  have hrec : A + K*q = K := by dsimp [K]; field_simp [(sub_pos.mpr hq).ne']; ring
  refine ⟨K, hK, ?_⟩
  have h (n : ℕ) (r : ℝ) (hr : 1 ≤ r) (T : Finset ℤ)
      (hlo : ∀ m ∈ T, r < |(m : ℝ)|) (hhi : ∀ m ∈ T, |(m : ℝ)| ≤ 2^n*r) :
      ∑ m ∈ T, ‖c m‖ ≤ K * r^a := by
    induction n generalizing r T with
    | zero =>
      have he : T = ∅ := eq_empty_iff_forall_notMem.mpr (fun m hm ↦ by
        have hh := hhi m hm
        simp at hh
        exact (not_lt_of_ge hh) (hlo m hm))
      simp only [he, sum_empty]
      positivity
    | succ n ih =>
      let L := T.filter fun m : ℤ ↦ |(m : ℝ)| ≤ 2*r
      let H := T.filter fun m : ℤ ↦ ¬ |(m : ℝ)| ≤ 2*r
      have hs := shell_norm_bound c hC hr L (fun m hm ↦ (mem_filter.mp hm).2)
        (htail r hr L (fun m hm ↦ hlo m (mem_filter.mp hm).1))
      have hh := ih (2*r) (by linarith) H (fun m hm ↦ lt_of_not_ge (mem_filter.mp hm).2)
        (fun m hm ↦ (hhi m (mem_filter.mp hm).1).trans_eq (by rw [pow_succ]; ring))
      calc
        _ = (∑ m ∈ L, ‖c m‖) + ∑ m ∈ H, ‖c m‖ :=
          (sum_filter_add_sum_filter_not T _ _).symm
        _ ≤ A*r^a + K*(2*r)^a := add_le_add hs hh
        _ = K*r^a := by
          rw [Real.mul_rpow (by norm_num) (by linarith : 0 ≤ r)]
          change A * r ^ a + K * (q * r ^ a) = _
          rw [← mul_assoc, ← add_mul, hrec]
  intro r hr T hlo
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (∑ m ∈ T, |(m : ℝ)|) (by norm_num : 1 < (2 : ℝ))
  exact h n r hr T hlo fun m hm ↦ (single_le_sum (f := fun m : ℤ ↦ |(m : ℝ)|)
    (fun _ _ ↦ abs_nonneg _) hm).trans (hn.le.trans (le_mul_of_one_le_right (by positivity) hr))

/-- The absolute coefficient series converges and its infinite tails obey the
same rate as the finite tails, for every real cutoff at least one. -/
theorem angular_norm_tail_of_sq_tail {E : Type*} [SeminormedAddCommGroup E]
    (c : ℤ → E) {ε C : ℝ} (hε : ε < 1/2) (hC : 0 ≤ C)
    (htail : ∀ r : ℝ, 1 ≤ r → ∀ T : Finset ℤ, (∀ m ∈ T, r < |(m : ℝ)|) →
      ∑ m ∈ T, ‖c m‖^2 ≤ C * r^(-2+2*ε)) :
    Summable (fun m ↦ ‖c m‖) ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℝ, 1 ≤ r →
      (∑' m : {m : ℤ // r < |(m : ℝ)|}, ‖c m‖) ≤ K * r^(-1/2+ε) := by
  classical
  obtain ⟨K,hK,h⟩ := finite_angular_norm_tail_of_sq_tail c hε hC htail
  constructor
  · apply summable_of_sum_le (c := (∑ m ∈ Icc (-1 : ℤ) 1, ‖c m‖) + K) (fun _ ↦ norm_nonneg _)
    intro T
    let P (m : ℤ) := 1 < |(m : ℝ)|
    have hsmall : T.filter (fun m ↦ ¬ P m) ⊆ Icc (-1 : ℤ) 1 := by
      intro m hm
      have hb := le_of_not_gt ((mem_filter.mp hm).2 : ¬1 < |(m : ℝ)|)
      have h₁ := (abs_le.mp hb).1
      have h₂ := (abs_le.mp hb).2
      apply mem_Icc.mpr
      exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩
    have hlo := Finset.sum_le_sum_of_subset_of_nonneg hsmall (fun m _ _ ↦ norm_nonneg (c m))
    have hhi := h 1 le_rfl (T.filter P) (fun m hm ↦ (mem_filter.mp hm).2)
    rw [one_rpow, mul_one] at hhi
    rw [← Finset.sum_filter_add_sum_filter_not T P, add_comm]
    exact add_le_add hlo hhi
  · refine ⟨K,hK,fun r hr ↦ Real.tsum_le_of_sum_le (fun _ ↦ norm_nonneg _) ?_⟩
    intro S
    let e := Function.Embedding.subtype (fun m : ℤ ↦ r < |(m : ℝ)|)
    have hb := h r hr (S.map e) (fun m hm ↦ by
      obtain ⟨x, _, rfl⟩ := mem_map.mp hm
      exact x.property)
    rw [sum_map] at hb
    exact hb

end CriticalPoint
