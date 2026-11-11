module

public import CriticalPoint.Asymptotics.SphereWavelengthSequence
import Mathlib.Tactic

/-! The annulus argument in Gu–Yau, Proposition 7.2. -/

public section
open Filter Metric Set
open scoped Manifold ContDiff Topology
namespace CriticalPoint.SphereWavelengthSequence

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
    {g : SmoothMetric M} (s : SphereWavelengthSequence g)

/-- The boundary maximum bounds the interior values in all but finitely many
of any pairwise disjoint sequence of bounded open sets. -/
theorem eventually_le_frontier_of_limit {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {U : Plane → ℝ} (hU : Continuous U)
    (hlim : ∀ K : Set Plane, IsCompact K → TendstoUniformlyOn (s.rescaled ∘ φ) U atTop K)
    (Ω : ℕ → Set Plane) (ho : ∀ n, IsOpen (Ω n)) (hc : ∀ n, IsCompact (closure (Ω n)))
    (hd : Pairwise fun i j ↦ Disjoint (Ω i) (Ω j)) :
    ∀ᶠ n in atTop, ∀ x ∈ Ω n, ∃ y ∈ frontier (Ω n), |U x| ≤ |U y| := by
  by_contra hn
  have hf : ∃ᶠ n in atTop, ∃ x ∈ Ω n, ∀ y ∈ frontier (Ω n), |U y| < |U x| := by
    apply (show ∃ᶠ n in atTop, ¬ ∀ x ∈ Ω n, ∃ y ∈ frontier (Ω n), |U x| ≤ |U y| from
      by simpa only [Filter.Frequently, not_not] using hn).mono
    intro n h
    push Not at h
    exact h
  obtain ⟨a, ha, hp⟩ := extraction_of_frequently_atTop hf
  let b (i : Fin (s.N+1)) := a i
  have hb : Function.Injective b := ha.injective.comp Fin.val_injective
  exact (Nat.not_succ_le_self s.N) (s.disjoint_peaks_le hφ hU hlim (Ω ∘ b)
    (fun i ↦ ho (b i)) (fun i ↦ hc (b i)) (fun _ _ hij ↦ hd (hb.ne hij)) (fun i ↦ hp i.val))

/-- Circle bounds on dyadic scales give the same polynomial growth exponent
throughout the plane, including the finitely many exceptional annuli. -/
theorem rpow_bound_of_dyadic_circle_bounds {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {U : Plane → ℝ} (hU : Continuous U)
    (hlim : ∀ K : Set Plane, IsCompact K → TendstoUniformlyOn (s.rescaled ∘ φ) U atTop K)
    (r : ℕ → ℝ) (hr : ∀ n : ℕ, (2:ℝ)^n < r n ∧ r n < 2^(n+1))
    {ε C : ℝ} (hC : 0 ≤ C)
    (hcircle : ∀ n x, ‖x‖ = r n → |U x| ≤ C * ((2:ℝ)^n) ^ ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ x, |U x| ≤ B * (1 + ‖x‖) ^ ε := by
  let Ω (n : ℕ) := (fun x : Plane ↦ ‖x‖) ⁻¹' Ioo (r n) (r (n+1))
  have hm : StrictMono r := strictMono_nat_of_lt_succ (fun n ↦ (hr n).2.trans (hr (n+1)).1)
  have ho (n : ℕ) : IsOpen (Ω n) := isOpen_Ioo.preimage continuous_norm
  have hc (n : ℕ) : IsCompact (closure (Ω n)) := by
    apply (isCompact_closedBall (0 : Plane) (r (n+1))).of_isClosed_subset isClosed_closure
    exact closure_minimal (fun x hx ↦ by simpa using (show ‖x‖ < r (n+1) from hx.2).le)
      isClosed_closedBall
  have hd : Pairwise fun i j ↦ Disjoint (Ω i) (Ω j) := by
    intro i j hij
    apply disjoint_left.mpr
    intro x hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact (hm.monotone (Nat.succ_le_of_lt h)).not_gt (hj.1.trans hi.2)
    · exact (hm.monotone (Nat.succ_le_of_lt h)).not_gt (hi.1.trans hj.2)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (s.eventually_le_frontier_of_limit hφ hU hlim Ω ho hc hd)
  have hw : Continuous (fun x : Plane ↦ U x / (1 + ‖x‖) ^ ε) :=
    hU.div ((continuous_const.add continuous_norm).rpow_const (fun x ↦ Or.inl
      (show 0 < 1 + ‖x‖ by positivity).ne'))
      (fun _ ↦ (Real.rpow_pos_of_pos (by positivity) _).ne')
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Plane) (r N)).exists_bound_of_continuousOn hw.continuousOn
  let D := max 1 (max B (C * max ((2:ℝ) ^ ε) ((5:ℝ) ^ (-ε))))
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left ..)
  have hB' : B ≤ D := (le_max_left ..).trans (le_max_right ..)
  have hC' : C * max ((2:ℝ) ^ ε) ((5:ℝ)^(-ε)) ≤ D := (le_max_right ..).trans (le_max_right ..)
  refine ⟨D, hD, fun x ↦ ?_⟩
  by_cases hx : ‖x‖ ≤ r N
  · have hb := hB x (by simpa using hx)
    rw [norm_div, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)] at hb
    exact (div_le_iff₀ (Real.rpow_pos_of_pos (by positivity) _)).mp (hb.trans hB')
  have hex : ∃ n, ‖x‖ < r n := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖x‖ (by norm_num : 1 < (2:ℝ))
    exact ⟨n, hn.trans (hr n).1⟩
  let k := Nat.find hex
  have hk : ‖x‖ < r k := Nat.find_spec hex
  have hNk : N < k := by
    by_contra! hn
    exact hx (hk.le.trans (hm.monotone hn))
  obtain ⟨n, hkn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [hkn] at hk hNk
  have hn : r n ≤ ‖x‖ := le_of_not_gt (Nat.find_min hex (show n < k by omega))
  have hbd (i : ℕ) (hni : n ≤ i) (hi : i ≤ n+1) (y : Plane) (hy : ‖y‖ = r i) :
      |U y| ≤ D * (1 + ‖x‖) ^ ε := by
    have h₂ : (2:ℝ)^i ≤ 2 * (1 + ‖x‖) := calc
      _ ≤ (2:ℝ)^(n+1) := pow_le_pow_right₀ (by norm_num) hi
      _ ≤ _ := by rw [pow_succ]; linarith [(hr n).1]
    have h₅ : (1 + ‖x‖) / 5 ≤ (2:ℝ)^i := by
      have hu := hk.trans (hr (n+1)).2
      rw [pow_succ, pow_succ] at hu
      linarith [one_le_pow₀ (a := (2:ℝ)) (by norm_num) (n := n),
        pow_le_pow_right₀ (a := (2:ℝ)) (by norm_num) hni]
    have hb : ((2:ℝ)^i)^ε ≤ max ((2:ℝ)^ε) ((5:ℝ)^(-ε)) * (1 + ‖x‖)^ε := by
      rcases le_total 0 ε with he | he
      · refine (Real.rpow_le_rpow (by positivity) h₂ he).trans ?_
        rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity)]
        gcongr
        exact le_max_left .. 
      · refine (Real.rpow_le_rpow_of_nonpos (by positivity) h₅ he).trans ?_
        rw [div_eq_inv_mul, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by norm_num),
          ← Real.rpow_neg (by norm_num)]
        gcongr
        exact le_max_right ..
    exact (hcircle i y hy).trans ((mul_le_mul_of_nonneg_left hb hC).trans
      ((mul_assoc ..).symm.le.trans (mul_le_mul_of_nonneg_right hC' (by positivity))))
  rcases hn.eq_or_lt with he | he
  · exact hbd n le_rfl (by omega) x he.symm
  obtain ⟨y, hy, hxy⟩ := hN n (by omega) x ⟨he, hk⟩
  have h := continuous_norm.frontier_preimage_subset (Ioo (r n) (r (n+1))) hy
  rw [frontier_Ioo (hm (Nat.lt_succ_self n))] at h
  rcases (show ‖y‖ = r n ∨ ‖y‖ = r (n+1) from h) with h | h
  · exact hxy.trans (hbd n le_rfl (by omega) y h)
  · exact hxy.trans (hbd (n+1) (by omega) le_rfl y h)

/-- Positive power bounds on the circles extend across the annuli. -/
theorem polynomial_growth_of_dyadic_circle_bounds {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {U : Plane → ℝ} (hU : Continuous U)
    (hlim : ∀ K : Set Plane, IsCompact K → TendstoUniformlyOn (s.rescaled ∘ φ) U atTop K)
    (r : ℕ → ℝ) (hr : ∀ n : ℕ, (2:ℝ)^n < r n ∧ r n < 2^(n+1))
    {ε C : ℝ} (_hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hcircle : ∀ n x, ‖x‖ = r n → |U x| ≤ C * ((2:ℝ)^n) ^ ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ x, |U x| ≤ B * (1 + ‖x‖) ^ ε :=
  s.rpow_bound_of_dyadic_circle_bounds hφ hU hlim r hr hC hcircle

/-- The exponential circle estimate of Lemma 7.1 and the logarithmic mean
bound (6.8) imply subpolynomial growth of the wavelength limit. -/
theorem polynomial_growth_of_log_energy_circles {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {U : Plane → ℝ} (hU : Continuous U)
    (hlim : ∀ K : Set Plane, IsCompact K → TendstoUniformlyOn (s.rescaled ∘ φ) U atTop K)
    {m : ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hcircle : ∀ R ≥ 1, ∃ r ∈ Ioo R (2 * R), ∀ x : Plane, ‖x‖ = r →
      U x ^ 2 ≤ A * Real.exp (m (2 * R)))
    (hmean : ∀ ε > 0, ∃ C : ℝ, ∀ R ≥ 1, m R ≤ C + ε * Real.log R)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ x, |U x| ≤ B * (1 + ‖x‖) ^ ε := by
  have hone (n : ℕ) : 1 ≤ (2 : ℝ)^n := one_le_pow₀ (by norm_num)
  choose r hr hb using fun n : ℕ ↦ hcircle ((2 : ℝ)^n) (hone n)
  obtain ⟨C, hC⟩ := hmean ε hε
  let D := A * Real.exp C * (2 : ℝ)^ε
  have hD : 0 ≤ D := by dsimp [D]; positivity
  apply s.polynomial_growth_of_dyadic_circle_bounds hφ hU hlim r
    (fun n ↦ ⟨(hr n).1, by simpa [pow_succ'] using (hr n).2⟩)
    hε.le (show 0 ≤ 1 + D by linarith)
  intro n x hx
  let R := (2 : ℝ)^n
  have hR : 1 ≤ R := hone n
  have hR' : 0 < R := zero_lt_one.trans_le hR
  have hmean' := Real.exp_le_exp.mpr (hC (2 * R) (by linarith))
  have heq : Real.exp (C + ε * Real.log (2 * R)) =
      Real.exp C * (2 : ℝ)^ε * R^ε := by
    rw [Real.exp_add, mul_comm ε, ← Real.rpow_def_of_pos (by positivity),
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hR'.le, mul_assoc]
  rw [heq] at hmean'
  have hsq : U x ^ 2 ≤ D * R ^ ε := (hb n x hx).trans
    ((mul_le_mul_of_nonneg_left hmean' hA).trans_eq (by dsimp [D]; ring))
  have hpow := Real.one_le_rpow hR hε.le
  change |U x| ≤ (1 + D) * R ^ ε
  nlinarith [sq_nonneg (|U x| - 1), sq_abs (U x), sq_nonneg (U x)]


end CriticalPoint.SphereWavelengthSequence
