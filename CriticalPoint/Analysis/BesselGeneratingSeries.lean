module

public import Mathlib.Analysis.SpecialFunctions.Bessel
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic

/-! Generating series for the integer-order Bessel modes in (A.4). -/

@[expose] public noncomputable section
open Complex

namespace CriticalPoint

private def besselIndexEquiv : ℤ × ℕ ≃ ℕ × ℕ where
  toFun p := (p.1.toNat + p.2, (-p.1).toNat + p.2)
  invFun p := ((p.1 : ℤ) - p.2, min p.1 p.2)
  left_inv := by rintro ⟨m,n⟩; ext <;> dsimp <;> omega
  right_inv := by rintro ⟨i,j⟩; ext <;> dsimp <;> omega

private def expTerm (x : ℂ) (n : ℕ) : ℂ := x ^ n / n.factorial

private theorem besselJ_nat_series (m : ℕ) (r : ℂ) :
    besselJ m r = ∑' k : ℕ, expTerm (r/2) (m+k) * expTerm (-(r/2)) k := by
  rw [besselJ, regularizedHGFun, regularizedHGFunSeries, ← FormalMultilinearSeries.ofScalarsSum,
    FormalMultilinearSeries.ofScalarsSum_eq_tsum, cpow_natCast, ← tsum_mul_left]
  apply tsum_congr
  intro k
  simp only [regularizedHGFunCoeff, Multiset.map_zero, Multiset.prod_zero,
    Multiset.map_singleton, Multiset.prod_singleton, smul_eq_mul, expTerm]
  rw [show (m : ℂ) + 1 + k = (↑(m+k : ℕ) : ℂ) + 1 by push_cast; ring,
    Gamma_nat_eq_factorial, pow_add]
  rw [show -(r / 2) ^ 2 = (-(r / 2)) * (r / 2) by ring, mul_pow]
  ring

/-- Taylor expansion at the origin in the integral angular frequency. -/
theorem besselJ_nat_eq_tsum (m : ℕ) (r : ℂ) :
    besselJ m r = ∑' k : ℕ, ((r/2)^(m+k) / (m+k).factorial) *
      ((-(r/2))^k / k.factorial) :=
  besselJ_nat_series m r

private theorem weighted_diagonal (r z : ℂ) (hz : z ≠ 0) (m : ℤ) :
    (∑' k : ℕ, expTerm (r/2*z) (besselIndexEquiv (m,k)).1 *
      expTerm (-(r/2)/z) (besselIndexEquiv (m,k)).2) = besselJ m r * z ^ m := by
  wlog h : 0 ≤ m generalizing r z m
  · obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -m by omega)
    have hm : m = -(a : ℤ) := by omega
    subst m
    have hneg := this (-r) z⁻¹ (inv_ne_zero hz) (a : ℤ) (by omega)
    rw [besselJ_int_neg] at hneg
    rw [Int.cast_neg, besselJ_neg_int, zpow_neg]
    convert hneg using 1
    · apply tsum_congr
      intro k
      simp [besselIndexEquiv, div_eq_mul_inv, mul_comm, mul_left_comm]
    · rw [inv_zpow]
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
  rw [Int.cast_natCast, besselJ_nat_series, zpow_natCast, ← tsum_mul_right]
  apply tsum_congr
  intro k
  simp only [besselIndexEquiv, Equiv.coe_fn_mk, Int.toNat_natCast, Int.toNat_neg_natCast,
    zero_add, expTerm, mul_pow, div_pow, pow_add]
  field_simp

/-- The Laurent generating identity for all nonzero complex angular parameters. -/
theorem hasSum_besselJ_generating (r z : ℂ) (hz : z ≠ 0) :
    HasSum (fun m : ℤ ↦ besselJ m r * z ^ m) (exp (r/2*(z-z⁻¹))) := by
  let x := r/2*z
  let y := -(r/2)/z
  have hsum (w : ℂ) : HasSum (expTerm w) (exp w) := by
    rw [exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp w
  have habs := summable_mul_of_summable_norm (NormedSpace.norm_expSeries_div_summable x)
    (NormedSpace.norm_expSeries_div_summable y)
  have hp := (hsum x).mul (hsum y) habs
  have hr := besselIndexEquiv.hasSum_iff.mpr hp
  have hrow (m : ℤ) : HasSum (fun k : ℕ ↦ expTerm x (besselIndexEquiv (m,k)).1 *
      expTerm y (besselIndexEquiv (m,k)).2) (besselJ m r * z ^ m) := by
    rw [← weighted_diagonal r z hz m]
    apply Summable.hasSum
    exact hr.summable.prod_factor m
  have h := hr.prod_fiberwise hrow
  rw [← exp_add] at h
  convert h using 2
  dsimp [x,y]
  ring

private theorem expTerm_hasSum (w : ℂ) : HasSum (expTerm w) (exp w) := by
  rw [exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp w

private theorem expTerm_firstMoment (w : ℂ) :
    HasSum (fun n : ℕ ↦ n * expTerm w n) (w * exp w) := by
  have h (n : ℕ) : ((n + 1 : ℕ) : ℂ) * expTerm w (n + 1) = w * expTerm w n := by
    simp only [expTerm, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    field_simp
  have hh := (expTerm_hasSum w).mul_left w
  have htail : HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * expTerm w (n + 1)) (w * exp w) :=
    hh.congr_fun h
  simpa using (hasSum_nat_add_iff (f := fun n : ℕ ↦ (n : ℂ) * expTerm w n) 1).mp htail

private theorem expProduct_hasSum {f g : ℕ → ℂ} {s t : ℂ} (hf : HasSum f s)
    (hg : HasSum g t) : HasSum (fun p : ℕ × ℕ ↦ f p.1 * g p.2) (s * t) :=
  hf.mul hg (summable_mul_of_summable_norm hf.summable.norm hg.summable.norm)

set_option maxHeartbeats 1200000 in
/-- The first angular moment of the Laurent generating series. Together the
two generating formulas give (A.4) on taking `z = exp (iφ)`. -/
theorem hasSum_besselJ_generating_firstMoment (r z : ℂ) (hz : z ≠ 0) :
    HasSum (fun m : ℤ ↦ m * (besselJ m r * z ^ m))
      (r/2*(z+z⁻¹) * exp (r/2*(z-z⁻¹))) := by
  let x := r/2*z
  let y := -(r/2)/z
  let a (p : ℕ × ℕ) := expTerm x p.1 * expTerm y p.2
  have hleft : HasSum (fun p : ℕ × ℕ ↦ ((p.1 : ℂ) * expTerm x p.1) * expTerm y p.2)
      ((x * exp x) * exp y) := expProduct_hasSum (expTerm_firstMoment x) (expTerm_hasSum y)
  have hright : HasSum (fun p : ℕ × ℕ ↦ expTerm x p.1 * ((p.2 : ℂ) * expTerm y p.2))
      (exp x * (y * exp y)) := expProduct_hasSum (expTerm_hasSum x) (expTerm_firstMoment y)
  have hpair : HasSum (fun p : ℕ × ℕ ↦ ((p.1 : ℂ) - p.2) * a p)
      ((x-y)*exp (x+y)) := by
    rw [exp_add, show (x-y) * (exp x * exp y) = x * exp x * exp y - exp x * (y * exp y) by ring]
    apply (hleft.sub hright).congr_fun
    intro p
    dsimp [a]
    ring
  have hpair' := besselIndexEquiv.hasSum_iff.mpr hpair
  have hs : Summable (fun p : ℤ × ℕ ↦ a (besselIndexEquiv p)) := by
    exact besselIndexEquiv.summable_iff.mpr
      (show Summable a from (expProduct_hasSum (expTerm_hasSum x) (expTerm_hasSum y)).summable)
  have hrow (m : ℤ) : HasSum (fun k : ℕ ↦
      (((besselIndexEquiv (m,k)).1 : ℂ) - (besselIndexEquiv (m,k)).2) *
      a (besselIndexEquiv (m,k))) (m * (besselJ m r * z ^ m)) := by
    have h := (hs.prod_factor m).hasSum.mul_left (m : ℂ)
    change HasSum _ ((m : ℂ) * ∑' k : ℕ, a (besselIndexEquiv (m,k))) at h
    have ht : (∑' k : ℕ, a (besselIndexEquiv (m,k))) = besselJ m r * z ^ m :=
      weighted_diagonal r z hz m
    rw [ht] at h
    apply h.congr_fun
    intro k
    congr 1
    exact_mod_cast (show ((besselIndexEquiv (m,k)).1 : ℤ) - (besselIndexEquiv (m,k)).2 = m by
      dsimp [besselIndexEquiv]; omega)
  have h := hpair'.prod_fiberwise hrow
  rwa [show x-y = r/2*(z+z⁻¹) by dsimp [x,y]; ring,
    show x+y = r/2*(z-z⁻¹) by dsimp [x,y]; ring] at h

end CriticalPoint
