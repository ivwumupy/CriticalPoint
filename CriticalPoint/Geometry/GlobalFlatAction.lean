module

public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic

/-! Extension of local Euclidean displacements by dyadic subdivision. -/

public section

open Filter Function
open scoped Topology

namespace CriticalPoint

/-- Translations acting locally with a uniform positive radius extend to an
action of the whole vector space. Each displacement acts by iterating a
sufficiently small dyadic subdivision. -/
theorem exists_global_translation_action
    {E S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 < r) (A : E → S → S) (hzero : A 0 = id)
    (hadd : ∀ u v : E, ‖u‖ < r → ‖v‖ < r → ‖u + v‖ < r →
      A (u + v) = A u ∘ A v) :
    ∃ T : E → S → S, (∀ v, ‖v‖ < r → T v = A v) ∧ T 0 = id ∧
      ∀ u v, T (u + v) = T u ∘ T v := by
  let d (n : ℕ) (v : E) := ((1 / 2 : ℝ) ^ n) • v
  let B (n : ℕ) (v : E) := (A (d n v))^[2 ^ n]
  have hhalf (n : ℕ) (v : E) : d (n+1) v = (1 / 2 : ℝ) • d n v := by
    simp only [d, pow_succ', smul_smul]
  have hle (n : ℕ) (v : E) : ‖d (n+1) v‖ ≤ ‖d n v‖ := by
    rw [hhalf, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    linarith [norm_nonneg (d n v)]
  have hstable (n : ℕ) (v : E) (hv : ‖d n v‖ < r) : B (n+1) v = B n v := by
    have hs := (hle n v).trans_lt hv
    have he : d (n+1) v + d (n+1) v = d n v := by
      rw [hhalf, ← add_smul]
      norm_num
    have hA := hadd _ _ hs hs (he ▸ hv)
    rw [he] at hA
    simp only [B, pow_succ', Function.iterate_mul, hA, Function.iterate_succ,
      Function.iterate_zero, id_comp]
  have hconst (v : E) (n : ℕ) (hv : ‖d n v‖ < r) :
      ∀ m ≥ n, ‖d m v‖ < r ∧ B m v = B n v := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact ⟨hv, rfl⟩
    | succ m _ ih =>
      exact ⟨(hle m v).trans_lt ih.1, (hstable m v ih.1).trans ih.2⟩
  have hsmall (v : E) : ∀ᶠ n : ℕ in atTop, ‖d n v‖ < r := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ (1 / 2 : ℝ) by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)
    have hlim : Tendsto (fun n ↦ d n v) atTop (𝓝 0) := by
      simpa only [zero_smul] using hpow.smul_const v
    exact hlim.norm.eventually_lt_const (by simpa using hr)
  choose k hk using fun v : E ↦ (hsmall v).exists
  let T (v : E) := B (k v) v
  have hT (v : E) (n : ℕ) (hv : ‖d n v‖ < r) : T v = B n v :=
    ((hconst v (k v) (hk v) (max n (k v)) (le_max_right ..)).2).symm.trans
      (hconst v n hv _ (le_max_left ..)).2
  have hlocal (v : E) (hv : ‖v‖ < r) : T v = A v := by
    simpa [B, d] using hT v 0 (by simpa [d] using hv)
  refine ⟨T, hlocal, (hlocal 0 (by simpa using hr)).trans hzero, ?_⟩
  intro u v
  obtain ⟨n, hu, hv, huv⟩ := ((hsmall u).and ((hsmall v).and (hsmall (u+v)))).exists
  rw [hT u n hu, hT v n hv, hT (u+v) n huv]
  have hsum : d n (u+v) = d n u + d n v := smul_add ..
  rw [hsum] at huv
  have hA := hadd _ _ hu hv huv
  have hcomm : Function.Commute (A (d n u)) (A (d n v)) := by
    have hA' := hadd _ _ hv hu (add_comm (d n u) (d n v) ▸ huv)
    rw [add_comm] at hA'
    exact congrFun (hA.symm.trans hA')
  simp only [B, hsum, hA, hcomm.comp_iterate]

end CriticalPoint
