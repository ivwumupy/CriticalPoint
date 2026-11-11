module

import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Nth
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# An interior disk with small mass along an increasing subsequence

For any nonempty open set in the complex plane, a sequence of nonnegative
integrable densities with a common upper bound on their total mass has one
interior disk on which an increasing subsequence has mass below any prescribed
positive threshold. The disk and the subsequence are both constructed.

Choose an integer `N` with `C < N * ε`. Inside a ball contained in the domain,
place `N` evenly spaced centers and choose one common radius small enough that
their closed disks are disjoint and remain inside the domain. Additivity of the
actual integrals on their disjoint open disks bounds the sum by the domain mass.
Thus each density has mass below `ε` on at least one disk. Native infinite
pigeonhole gives one disk chosen infinitely often; `Nat.nth` enumerates its
infinite fiber strictly increasingly.

This formalizes Gu–Yau, `critical-points.pdf`, Theorem 5.4, pp.18–19,
text extraction lines823–832. Taking `ε = π/2` supplies a uniform strict flux
margin before the cutoff/weak-Stokes/harmonic-disk assembly. No disk family,
smallness assertion, selected subsequence, or finite domain volume is assumed.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

open MeasureTheory Set Filter Metric
open scoped Topology

namespace CriticalPoint

theorem exists_disjoint_closedBalls_in_open {Ω : Set ℂ} (hΩ : IsOpen Ω) (hne : Ω.Nonempty) (N : ℕ) :
    ∃ (c : Fin N → ℂ) (r : ℝ), 0 < r ∧
      (∀ i, closedBall (c i) r ⊆ Ω) ∧
      Pairwise (fun i j ↦ Disjoint (closedBall (c i) r) (closedBall (c j) r)) := by
  obtain ⟨c₀, hc₀⟩ := hne
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.isOpen_iff.mp hΩ c₀ hc₀
  let δ : ℝ := ρ / ((N : ℝ) + 1)
  have hden : 0 < (N : ℝ) + 1 := by positivity
  have hδ : 0 < δ := div_pos hρ hden
  have hδeq : ((N : ℝ) + 1) * δ = ρ := by dsimp [δ]; field_simp
  let c : Fin N → ℂ := fun i ↦ c₀ + (((i.val : ℝ) * δ : ℝ) : ℂ)
  refine ⟨c, δ / 4, by positivity, ?_, ?_⟩
  · intro i z hz
    apply hρsub
    have hi : (i.val : ℝ) + 1 ≤ N := by exact_mod_cast i.isLt
    have hnorm : dist (c i) c₀ = (i.val : ℝ) * δ := by
      simp [c, dist_eq_norm, Complex.norm_real, Real.norm_eq_abs, hδ.le]
    have hzdist : dist z (c i) ≤ δ / 4 := hz
    have htri := dist_triangle z (c i) c₀
    rw [hnorm] at htri
    rw [mem_ball]
    nlinarith
  · intro i j hij
    apply closedBall_disjoint_closedBall
    have hd : dist (c i) (c j) = |(i.val : ℝ) - j.val| * δ := by
      simp only [c, dist_eq_norm, add_sub_add_left_eq_sub]
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← sub_mul, abs_mul,
        abs_of_pos hδ]
    rw [hd]
    have hval : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    have hsep : 1 ≤ |(i.val : ℝ) - j.val| := by
      rcases lt_or_gt_of_ne hval with h | h
      · have h' : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast h
        rw [abs_of_nonpos (by linarith)]
        linarith
      · have h' : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast h
        rw [abs_of_nonneg (by linarith)]
        linarith
    nlinarith





private theorem finite_disk_small_integral
    {Ω : Set ℂ} {e : ℂ → ℝ} (he : IntegrableOn e Ω volume)
    (hnonneg : ∀ᵐ z ∂volume.restrict Ω, 0 ≤ e z)
    {N : ℕ} {c : Fin N → ℂ} {r C ε : ℝ}
    (hsub : ∀ i, closedBall (c i) r ⊆ Ω)
    (hdisj : Pairwise (fun i j ↦ Disjoint (closedBall (c i) r) (closedBall (c j) r)))
    (hbudget : (∫ z in Ω, e z) ≤ C) (hN : C < (N : ℝ) * ε) :
    ∃ i, (∫ z in ball (c i) r, e z) < ε := by
  classical
  have hbi (i : Fin N) : IntegrableOn e (ball (c i) r) volume :=
    he.mono_set (ball_subset_closedBall.trans (hsub i))
  have hsum : (∑ i : Fin N, ∫ z in ball (c i) r, e z) ≤ C := by
    rw [← integral_iUnion_fintype (fun _ ↦ measurableSet_ball)
      (fun i j hij ↦ (hdisj hij).mono ball_subset_closedBall ball_subset_closedBall) hbi]
    apply le_trans (setIntegral_mono_set he hnonneg ?_) hbudget
    exact Eventually.of_forall (iUnion_subset (fun i ↦ ball_subset_closedBall.trans (hsub i)))
  by_contra hnot
  have hge : ∀ i : Fin N, ε ≤ ∫ z in ball (c i) r, e z := by
    simpa only [not_exists, not_lt] using hnot
  have hsumge := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hge i)
  have hcalc : (N : ℝ) * ε ≤ ∑ i : Fin N, ∫ z in ball (c i) r, e z := by
    simpa using hsumge
  linarith

/-- Some member of any sufficiently large disjoint disk family has small
mass for infinitely many indices. The centers may be prescribed in advance. -/
theorem exists_small_disk_of_disjoint_family
    {Ω : Set ℂ} {e : ℕ → ℂ → ℝ}
    (he : ∀ n, IntegrableOn (e n) Ω volume)
    (hnonneg : ∀ n, ∀ᵐ z ∂volume.restrict Ω, 0 ≤ e n z)
    {C ε : ℝ} (hbudget : ∀ n, (∫ z in Ω, e n z) ≤ C)
    {N : ℕ} (hNε : C < (N : ℝ) * ε) (c : Fin N → ℂ) (r : ℝ)
    (hsub : ∀ i, closedBall (c i) r ⊆ Ω)
    (hdisj : Pairwise fun i j ↦ Disjoint (closedBall (c i) r) (closedBall (c j) r)) :
    ∃ (i : Fin N) (m : ℕ → ℕ), StrictMono m ∧
      ∀ l, (∫ z in ball (c i) r, e (m l) z) < ε := by
  classical
  have hsmall (n : ℕ) : ∃ i : Fin N, (∫ z in ball (c i) r, e n z) < ε :=
    finite_disk_small_integral (he n) (hnonneg n) hsub hdisj (hbudget n) hNε
  choose pick hpick using hsmall
  obtain ⟨i, hinf⟩ := Finite.exists_infinite_fiber pick
  have hfiber : {n : ℕ | pick n = i}.Infinite := by
    exact Set.infinite_coe_iff.mp hinf
  let m : ℕ → ℕ := Nat.nth (fun n ↦ pick n = i)
  refine ⟨i, m, Nat.nth_strictMono hfiber, ?_⟩
  intro l
  have hml : pick (m l) = i := Nat.nth_mem_of_infinite hfiber l
  simpa only [hml] using hpick (m l)

/-- A nonnegative uniformly bounded mass budget has one interior disk on which
an increasing subsequence has uniformly small mass. -/
theorem exists_disk_subsequence_integral_lt
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    {e : ℕ → ℂ → ℝ} (he : ∀ n, IntegrableOn (e n) Ω volume)
    (hnonneg : ∀ n, ∀ᵐ z ∂volume.restrict Ω, 0 ≤ e n z)
    {C : ℝ} (hbudget : ∀ n, (∫ z in Ω, e n z) ≤ C)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (c : ℂ) (r : ℝ) (m : ℕ → ℕ), 0 < r ∧ closedBall c r ⊆ Ω ∧
      StrictMono m ∧ ∀ l, (∫ z in ball c r, e (m l) z) < ε := by
  classical
  obtain ⟨N, hN⟩ := exists_nat_gt (C / ε)
  have hNε : C < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
  obtain ⟨c, r, hr, hsub, hdisj⟩ := exists_disjoint_closedBalls_in_open hΩ hne N
  obtain ⟨i, m, hm, hsmall⟩ := exists_small_disk_of_disjoint_family he hnonneg hbudget
    hNε c r hsub hdisj
  exact ⟨c i, r, m, hr, hsub i, hm, hsmall⟩

end CriticalPoint
