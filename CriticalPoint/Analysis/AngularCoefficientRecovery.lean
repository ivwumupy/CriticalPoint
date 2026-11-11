module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic

/-! The three-column recovery argument in Gu–Yau, Proposition 7.4. -/

@[expose] public section
open Set Submodule

namespace CriticalPoint

/-- Column `j` of the quadratic expressions in (7.2). -/
def angularProductColumn (c : ℤ → ℂ) (j m : ℤ) : ℂ :=
  c (m - 4) * c j - 2 * c (m - 2) * c (j - 2) + c m * c (j - 4)

private def shiftTwo (c : ℤ → ℂ) (m : ℤ) : ℂ := c (m - 2)
private def shiftFour (c : ℤ → ℂ) (m : ℤ) : ℂ := c (m - 4)

private theorem column_eq (c : ℤ → ℂ) (j : ℤ) :
    angularProductColumn c j =
      c j • shiftFour c - (2 * c (j - 2)) • shiftTwo c + c (j - 4) • c := by
  ext m
  change _ = c j * c (m - 4) - (2 * c (j - 2)) * c (m - 2) + c (j - 4) * c m
  unfold angularProductColumn
  ring

/-- Failure of quadratic recovery forces a repeated-root recurrence for
the shift by two. -/
theorem exists_repeated_root_of_notMem_column_span (c : ℤ → ℂ)
    (hc : c ∉ span ℂ (range (angularProductColumn c))) :
    ∃ α : ℂ, α ≠ 0 ∧ ∀ m : ℤ,
      c (m - 4) - 2 * α * c (m - 2) + α ^ 2 * c m = 0 := by
  obtain ⟨L, hLc, hker⟩ := Submodule.exists_le_ker_of_notMem hc
  let ℓ := (L c)⁻¹ • L
  have hℓ : ℓ c = 1 := by simp [ℓ, hLc]
  let α := ℓ (shiftTwo c)
  let β := ℓ (shiftFour c)
  have hrow (j : ℤ) :
      c (j - 4) - 2 * α * c (j - 2) + β * c j = 0 := by
    have hL : L (angularProductColumn c j) = 0 :=
      hker (subset_span (mem_range_self j))
    have h : ℓ (angularProductColumn c j) = 0 := by simp [ℓ, hL]
    rw [column_eq] at h
    simp only [map_add, map_sub, map_smul, smul_eq_mul, hℓ, mul_one] at h
    dsimp [α, β]
    linear_combination h
  have hseq : shiftFour c - (2 * α) • shiftTwo c + β • c = 0 := by
    ext j
    exact hrow j
  have h := congrArg ℓ hseq
  simp only [map_add, map_sub, map_smul, smul_eq_mul, hℓ, mul_one, map_zero] at h
  have hβα : β = α ^ 2 := by
    change β - 2 * α * α + β = 0 at h
    linear_combination h / 2
  have hα : α ≠ 0 := by
    intro hz
    apply hc
    have hzero : c = 0 := by
      funext m
      simpa [hz, hβα] using hrow (m + 4)
    rw [hzero]
    exact zero_mem _
  exact ⟨α, hα, fun j ↦ hβα ▸ hrow j⟩

/-- If the shift has no repeated-root recurrence, at most three quadratic
columns recover all angular coefficients with the same weights. -/
theorem angular_coefficients_of_no_repeated_root (c : ℤ → ℂ)
    (hc : ∀ α : ℂ, α ≠ 0 → ∃ m : ℤ,
      c (m - 4) - 2 * α * c (m - 2) + α ^ 2 * c m ≠ 0) :
    ∃ (n : ℕ) (_ : n ≤ 3) (j : Fin n → ℤ) (η : Fin n → ℂ),
      ∀ m, c m = ∑ i, η i * angularProductColumn c (j i) m := by
  classical
  have hmem : c ∈ span ℂ (range (angularProductColumn c)) := by
    by_contra h
    obtain ⟨α, hα, hall⟩ := exists_repeated_root_of_notMem_column_span c h
    obtain ⟨m, hm⟩ := hc α hα
    exact hm (hall m)
  let t : Finset (ℤ → ℂ) := {c, shiftTwo c, shiftFour c}
  have hcols : range (angularProductColumn c) ⊆ span ℂ (↑t : Set (ℤ → ℂ)) := by
    rintro _ ⟨j, rfl⟩
    rw [column_eq]
    exact add_mem (sub_mem (smul_mem _ _ (subset_span (by simp [t])))
      (smul_mem _ _ (subset_span (by simp [t])))) (smul_mem _ _ (subset_span (by simp [t])))
  obtain ⟨b, hb, hspan, hind⟩ := exists_linearIndependent ℂ (range (angularProductColumn c))
  obtain ⟨hfin, hcard⟩ := exists_finite_card_le_of_finite_of_linearIndependent_of_span
    t.finite_toSet (show LinearIndepOn ℂ id b from hind) (hb.trans hcols)
  let := hfin.fintype
  have h3 : Fintype.card b ≤ 3 := by
    have ht : t.card ≤ 3 := by
      calc t.card ≤ ({shiftTwo c, shiftFour c} : Finset _).card + 1 := Finset.card_insert_le ..
           _ ≤ (({shiftFour c} : Finset _).card + 1) + 1 := by gcongr; exact Finset.card_insert_le ..
           _ = 3 := by simp
    simpa using (show hfin.toFinset.card ≤ 3 from hcard.trans (by simpa using ht))
  let e := (Fintype.equivFin b).symm
  choose j hj using (fun x : b ↦ hb x.property)
  have hr : range (fun i : Fin (Fintype.card b) ↦ angularProductColumn c (j (e i))) = b := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      change angularProductColumn c (j (e i)) ∈ b
      rw [hj]
      exact (e i).property
    · intro hx
      obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
      exact ⟨i, (hj (e i)).trans (congrArg Subtype.val hi)⟩
  rw [← hspan, ← hr] at hmem
  obtain ⟨η, hη⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem
  refine ⟨_, h3, j ∘ e, η, fun m ↦ ?_⟩
  simpa [Finset.sum_apply] using congrFun hη.symm m

private theorem repeated_root_unique (c : ℤ → ℂ) (hn : c ≠ 0) (α β : ℂ)
    (ha : ∀ m, c (m - 4) - 2 * α * c (m - 2) + α ^ 2 * c m = 0)
    (hb : ∀ m, c (m - 4) - 2 * β * c (m - 2) + β ^ 2 * c m = 0) :
    α = β := by
  by_contra h
  have hdiff : α - β ≠ 0 := sub_ne_zero.mpr h
  have hfirst (m : ℤ) : 2 * c (m - 2) - (α + β) * c m = 0 := by
    apply (mul_eq_zero.mp (show (α - β) * (2 * c (m - 2) - (α + β) * c m) = 0 by
      linear_combination hb m - ha m)).resolve_left hdiff
  apply hn
  funext m
  have h4 := hfirst (m - 2)
  rw [show m - 2 - 2 = m - 4 by omega] at h4
  apply (mul_eq_zero.mp (show (α - β) ^ 2 * c m = 0 by
    linear_combination 4 * ha m - 2 * h4 + (4 * α - (α + β)) * hfirst m)).resolve_left
      (pow_ne_zero _ hdiff)

/-- The symmetry of the coefficients of a real Helmholtz solution forces
the repeated root of its shift recurrence to have modulus one. -/
theorem norm_repeated_root_eq_one (c : ℤ → ℂ) (hn : c ≠ 0)
    (hs : ∀ m, c (-m) = (-1 : ℂ) ^ m * star (c m)) {α : ℂ} (hα : α ≠ 0)
    (ha : ∀ m, c (m - 4) - 2 * α * c (m - 2) + α ^ 2 * c m = 0) :
    ‖α‖ = 1 := by
  have hstar : star α ≠ 0 := by simpa using hα
  have hb (m : ℤ) :
      c (m - 4) - 2 * (star α)⁻¹ * c (m - 2) + ((star α)⁻¹) ^ 2 * c m = 0 := by
    have hr := ha (-(m - 4))
    rw [show -(m - 4) - 4 = -m by omega, show -(m - 4) - 2 = -(m - 2) by omega,
      hs m, hs (m - 2), hs (m - 4)] at hr
    have h2 : (-1 : ℂ) ^ (m - 2) = (-1 : ℂ) ^ m := by
      rw [zpow_sub₀ (by norm_num : (-1 : ℂ) ≠ 0)]
      norm_num
    have h4 : (-1 : ℂ) ^ (m - 4) = (-1 : ℂ) ^ m := by
      rw [zpow_sub₀ (by norm_num : (-1 : ℂ) ≠ 0)]
      norm_num
    rw [h2, h4] at hr
    have hr' : star (c m) - 2 * α * star (c (m - 2)) + α ^ 2 * star (c (m - 4)) = 0 := by
      apply (mul_eq_zero.mp (show (-1 : ℂ) ^ m * _ = 0 by linear_combination hr)).resolve_left
        (zpow_ne_zero _ (by norm_num))
    have hk := congrArg star hr'
    simp only [star_add, star_sub, star_mul', star_pow, star_ofNat, star_zero, star_star] at hk
    field_simp
    linear_combination hk
  have heq := repeated_root_unique c hn α (star α)⁻¹ ha hb
  have hprod : α * star α = 1 := by
    conv_lhs => lhs; rw [heq]
    exact inv_mul_cancel₀ hstar
  have habs := congrArg norm hprod
  simp only [norm_mul, norm_star, norm_one] at habs
  nlinarith [norm_nonneg α]

/-- Vanishing second differences on the integers give an affine sequence. -/
private theorem affine_of_second_difference (u : ℤ → ℂ)
    (h : ∀ k, u (k + 1) - 2 * u k + u (k - 1) = 0) (k : ℤ) :
    u k = u 0 + k * (u 1 - u 0) := by
  have hδ (j : ℤ) : u (j + 1) - u j = u 1 - u 0 := by
    induction j using Int.inductionOn' (b := 0) with
    | zero => simp
    | succ j _ ih =>
      have hh := h (j + 1)
      rw [add_sub_cancel_right] at hh
      linear_combination hh + ih
    | pred j _ ih =>
      rw [sub_add_cancel]
      linear_combination ih - h j
  induction k using Int.inductionOn' (b := 0) with
  | zero => simp
  | succ k _ ih =>
    push_cast
    linear_combination hδ k + ih
  | pred k _ ih =>
    have hh := hδ (k - 1)
    rw [sub_add_cancel] at hh
    push_cast
    linear_combination ih - hh

/-- In the exceptional case of Proposition 7.4 the real Fourier coefficients
have the paper's explicit exponential-affine form on both parity classes. -/
theorem angular_coefficients_of_repeated_root (c : ℤ → ℂ) (hn : c ≠ 0)
    (hs : ∀ m, c (-m) = (-1 : ℂ) ^ m * star (c m)) {α : ℂ} (hα : α ≠ 0)
    (ha : ∀ m, c (m - 4) - 2 * α * c (m - 2) + α ^ 2 * c m = 0) :
    ∃ ζ A B : ℂ, ‖ζ‖ = 1 ∧ ζ ^ 2 = α ∧
      ∀ m : ℤ, ζ ^ m * c m = A + (-1 : ℂ) ^ m * star A +
        m * (B - (-1 : ℂ) ^ m * star B) := by
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq α zero_lt_two
  have hnζ : ‖ζ‖ = 1 := by
    have hh := norm_repeated_root_eq_one c hn hs hα ha
    rw [← hζ, norm_pow] at hh
    nlinarith [norm_nonneg ζ]
  have hz : ζ ≠ 0 := fun h ↦ by simp [h] at hnζ
  let d (m : ℤ) := ζ ^ m * c m
  have hd (m : ℤ) : d (m + 2) - 2 * d m + d (m - 2) = 0 := by
    have hh := ha (m + 2)
    rw [show m + 2 - 4 = m - 2 by omega, add_sub_cancel_right, ← hζ] at hh
    simp only [d, zpow_add₀ hz, zpow_sub₀ hz]
    field_simp
    linear_combination ζ ^ m * hh
  have hds (m : ℤ) : d (-m) = (-1 : ℂ) ^ m * star (d m) := by
    change ζ ^ (-m) * c (-m) = _
    rw [zpow_neg, hs]
    have hinv : star ζ = ζ⁻¹ := (Complex.inv_eq_conj hnζ).symm
    simp [d, star_mul', hinv, mul_left_comm, mul_comm]
  let a := d 0
  let b := (d 2 - a) / 2
  let t := (d 1 + d (-1)) / 2
  let s := (d 1 - d (-1)) / 2
  have hastar : star a = a := by simpa [a] using (hds 0).symm
  have hbStar : star b = -b := by
    have h2 : d (-2) = star (d 2) := by simpa using hds 2
    have h0 := hd 0
    norm_num at h0
    simp only [b, star_div₀, star_sub, star_ofNat, hastar]
    change (star (d 2) - d 0) / 2 = -((d 2 - d 0) / 2)
    linear_combination (h0 - h2) / 2
  have hm1 : d (-1) = -star (d 1) := by simpa using hds 1
  have htStar : star t = -t := by
    simp only [t, star_div₀, star_add, star_ofNat, hm1, star_neg, star_star]
    ring
  have hsStar : star s = s := by
    simp only [s, star_div₀, star_sub, star_ofNat, hm1, star_neg, star_star]
    ring
  refine ⟨ζ, (a + t) / 2, (b + s) / 2, hnζ, hζ, fun m ↦ ?_⟩
  have hclass (i k : ℤ) :
      d (i + 2*k) = d i + k * (d (i + 2) - d i) := by
    have hdiff (j : ℤ) :
        d (i + 2*(j+1)) - 2 * d (i + 2*j) + d (i + 2*(j-1)) = 0 := by
      rw [show i + 2 * (j + 1) = (i + 2*j) + 2 by omega,
        show i + 2 * (j - 1) = (i + 2*j) - 2 by omega]
      exact hd _
    simpa using affine_of_second_difference (fun k ↦ d (i + 2*k)) hdiff k
  rcases Int.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · have he : Even m := ⟨k, hk⟩
    rw [he.neg_one_zpow]
    change d m = _
    have hd0 := hclass 0 k
    simp only [zero_add] at hd0
    have hm : m = 2*k := by omega
    rw [hm, hd0]
    simp only [star_div₀, star_add, star_ofNat, hastar, htStar, hbStar, hsStar, one_mul]
    push_cast
    dsimp [b, a]
    ring
  · have ho : Odd m := ⟨k, hk⟩
    rw [ho.neg_one_zpow]
    change d m = _
    have hm : m = -1 + 2*(k+1) := by omega
    rw [hm, hclass (-1) (k+1)]
    simp only [star_div₀, star_add, star_ofNat, hastar, htStar, hbStar, hsStar]
    norm_num
    dsimp [s,t]
    ring

end CriticalPoint
