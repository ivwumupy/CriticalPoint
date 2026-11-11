module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

/-!
# Native finite-order L2 weak jets

`HasL2WeakJet U n u C` records actual L2 scalar weak derivatives through order
`n` on an open Euclidean domain, all with norm at most the same nonnegative
constant `C`. Each successor uses native smooth compact scalar tests and actual
constant directions from the standard real orthonormal basis. No smoothness or
elliptic regularity of the original function is assumed by this bookkeeping
predicate. Addition, domain restriction, almost-everywhere identification, bound
monotonicity, and order reduction retain the genuine weak identities and norms.

The principal extraction theorem produces one coherent family indexed by ordered
basis words. Prepending a direction means differentiating the corresponding
word's scalar field in that direction. Induction chooses the actual child jets;
reading a word through its last entry implements this orientation without
assuming that weak derivatives commute. Every extracted field retains all the
remaining actual weak derivatives, L2 membership and the original common bound.

This is reusable weak-derivative bookkeeping for the genuine local elliptic
bootstrap and its native Sobolev bridge in the surface regularity underlying
Gu–Yau, `critical-points.pdf`, Theorem 1.2. Elliptic estimates producing these
jets and smooth representative theorems consuming them are separate results.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace CriticalPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def HasL2WeakJet (U : TopologicalSpace.Opens E) : ℕ → (E → ℝ) → ℝ → Prop
  | 0, u, C => 0 ≤ C ∧ MemLp u 2 (volume.restrict U) ∧
      eLpNorm u 2 (volume.restrict U) ≤ ENNReal.ofReal C
  | n + 1, u, C => 0 ≤ C ∧ MemLp u 2 (volume.restrict U) ∧
      eLpNorm u 2 (volume.restrict U) ≤ ENNReal.ofReal C ∧
      ∃ d : Fin (Module.finrank ℝ E) → E → ℝ,
        (∀ i, HasL2WeakJet U n (d i) C) ∧
        ∀ (i : Fin (Module.finrank ℝ E)) (ψ : TestFunction U ℝ ⊤),
          (∫ x in U, u x * fderiv ℝ (ψ : E → ℝ) x (stdOrthonormalBasis ℝ E i)) =
            -(∫ x in U, d i x * ψ x)

theorem HasL2WeakJet.nonneg {U : TopologicalSpace.Opens E} {n : ℕ} {u : E → ℝ} {C : ℝ}
    (h : HasL2WeakJet U n u C) : 0 ≤ C := by
  cases n <;> exact h.1

theorem HasL2WeakJet.memLp {U : TopologicalSpace.Opens E} {n : ℕ} {u : E → ℝ} {C : ℝ}
    (h : HasL2WeakJet U n u C) : MemLp u 2 (volume.restrict U) := by
  cases n <;> exact h.2.1

theorem HasL2WeakJet.norm_le {U : TopologicalSpace.Opens E} {n : ℕ} {u : E → ℝ} {C : ℝ}
    (h : HasL2WeakJet U n u C) : eLpNorm u 2 (volume.restrict U) ≤ ENNReal.ofReal C := by
  cases n with
  | zero => exact h.2.2
  | succ n => exact h.2.2.1

theorem HasL2WeakJet.mono {U : TopologicalSpace.Opens E} {n : ℕ} {u : E → ℝ} {C D : ℝ}
    (h : HasL2WeakJet U n u C) (hCD : C ≤ D) : HasL2WeakJet U n u D := by
  induction n generalizing u with
  | zero => exact ⟨h.nonneg.trans hCD, h.memLp, h.norm_le.trans (ENNReal.ofReal_le_ofReal hCD)⟩
  | succ n ih =>
    obtain ⟨hC, hu, hnu, d, hd, hid⟩ := h
    exact ⟨hC.trans hCD, hu, hnu.trans (ENNReal.ofReal_le_ofReal hCD), d,
      fun i ↦ ih (hd i), hid⟩

theorem HasL2WeakJet.zero (U : TopologicalSpace.Opens E) (n : ℕ) :
    HasL2WeakJet U n (fun _ : E ↦ (0 : ℝ)) 0 := by
  induction n with
  | zero => exact ⟨le_rfl, MemLp.zero, by simp⟩
  | succ n ih =>
    refine ⟨le_rfl, MemLp.zero, by simp, fun _ ↦ 0, fun _ ↦ ih, ?_⟩
    intro i ψ
    simp

theorem HasL2WeakJet.add {U : TopologicalSpace.Opens E} {n : ℕ}
    {u w : E → ℝ} {C D : ℝ} (hu : HasL2WeakJet U n u C) (hw : HasL2WeakJet U n w D) :
    HasL2WeakJet U n (u + w) (C + D) := by
  have hn : eLpNorm (u + w) 2 (volume.restrict U) ≤ ENNReal.ofReal (C + D) := by
    apply (eLpNorm_add_le (by norm_num : (1 : ENNReal) ≤ 2)).trans
    exact (add_le_add hu.norm_le hw.norm_le).trans_eq
      (ENNReal.ofReal_add hu.nonneg hw.nonneg).symm
  induction n generalizing u w with
  | zero => exact ⟨add_nonneg hu.nonneg hw.nonneg, hu.memLp.add hw.memLp, hn⟩
  | succ n ih =>
    obtain ⟨hC, hu, hnu, du, hdu, hiu⟩ := hu
    obtain ⟨hD, hw, hnw, dw, hdw, hiw⟩ := hw
    refine ⟨add_nonneg hC hD, hu.add hw, hn, du + dw, fun i ↦ ih (hdu i) (hdw i) ?_, ?_⟩
    · apply (eLpNorm_add_le (by norm_num : (1 : ENNReal) ≤ 2)).trans
      exact (add_le_add (hdu i).norm_le (hdw i).norm_le).trans_eq
        (ENNReal.ofReal_add (hdu i).nonneg (hdw i).nonneg).symm
    · intro i ψ
      have hDψ : MemLp (fun x ↦ fderiv ℝ (ψ : E → ℝ) x (stdOrthonormalBasis ℝ E i)) 2 (volume.restrict U) := by
        have hdc : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ (ψ : E → ℝ)) := ψ.contDiff.fderiv_right (by simp)
        apply (hdc.continuous.clm_apply continuous_const).memLp_of_hasCompactSupport
        exact (ψ.hasCompactSupport.fderiv ℝ).comp_left (g := fun L : E →L[ℝ] ℝ ↦ L (stdOrthonormalBasis ℝ E i)) (by simp)
      have hψ : MemLp (ψ : E → ℝ) 2 (volume.restrict U) :=
        ψ.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport
      have huD : Integrable (fun x ↦ u x * fderiv ℝ (ψ : E → ℝ) x (stdOrthonormalBasis ℝ E i)) (volume.restrict U) := hu.integrable_mul hDψ
      have hwD : Integrable (fun x ↦ w x * fderiv ℝ (ψ : E → ℝ) x (stdOrthonormalBasis ℝ E i)) (volume.restrict U) := hw.integrable_mul hDψ
      have hduψ : Integrable (fun x ↦ du i x * ψ x) (volume.restrict U) := (hdu i).memLp.integrable_mul hψ
      have hdwψ : Integrable (fun x ↦ dw i x * ψ x) (volume.restrict U) := (hdw i).memLp.integrable_mul hψ
      simp only [Pi.add_apply, add_mul]
      rw [integral_add huD hwD, integral_add hduψ hdwψ, hiu i ψ, hiw i ψ]
      ring

private theorem restrict_weak_derivative
    {U V : TopologicalSpace.Opens E} {u w : E → ℝ} (v : E)
    (hVU : (V : Set E) ⊆ (U : Set E))
    (hweak : ∀ ψ : TestFunction U ℝ ⊤,
      (∫ x in U, u x * fderiv ℝ (ψ : E → ℝ) x v) = -(∫ x in U, w x * ψ x)) :
    ∀ ψ : TestFunction V ℝ ⊤,
      (∫ x in V, u x * fderiv ℝ (ψ : E → ℝ) x v) = -(∫ x in V, w x * ψ x) := by
  intro ψ
  let ψ₀ : TestFunction U ℝ ⊤ :=
    ⟨(ψ : E → ℝ), ψ.contDiff, ψ.hasCompactSupport, ψ.tsupport_subset.trans hVU⟩
  have htest := hweak ψ₀
  change (∫ x in U, u x * fderiv ℝ (ψ : E → ℝ) x v) = -(∫ x in U, w x * ψ x) at htest
  have hz (x : E) (hx : x ∉ (V : Set E)) : ψ x = 0 ∧ fderiv ℝ (ψ : E → ℝ) x = 0 := by
    have hs : x ∉ tsupport (ψ : E → ℝ) := fun hm ↦ hx (ψ.tsupport_subset hm)
    exact ⟨image_eq_zero_of_notMem_tsupport hs, fderiv_of_notMem_tsupport ℝ hs⟩
  have hsu : (∫ x in U, u x * fderiv ℝ (ψ : E → ℝ) x v) =
      ∫ x, u x * fderiv ℝ (ψ : E → ℝ) x v := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [(hz x (fun hm ↦ hx (hVU hm))).2, zero_apply, mul_zero]
  have hsw : (∫ x in U, w x * ψ x) = ∫ x, w x * ψ x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [(hz x (fun hm ↦ hx (hVU hm))).1, mul_zero]
  have hsvu : (∫ x in V, u x * fderiv ℝ (ψ : E → ℝ) x v) =
      ∫ x, u x * fderiv ℝ (ψ : E → ℝ) x v := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [(hz x hx).2, zero_apply, mul_zero]
  have hsvw : (∫ x in V, w x * ψ x) = ∫ x, w x * ψ x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [(hz x hx).1, mul_zero]
  rw [hsu, hsw] at htest
  rw [hsvu, hsvw]
  exact htest

theorem HasL2WeakJet.restrict {U V : TopologicalSpace.Opens E} {n : ℕ}
    {u : E → ℝ} {C : ℝ} (h : HasL2WeakJet U n u C) (hVU : (V : Set E) ⊆ (U : Set E)) :
    HasL2WeakJet V n u C := by
  have hm : volume.restrict (V : Set E) ≤ volume.restrict (U : Set E) :=
    Measure.restrict_mono hVU le_rfl
  induction n generalizing u with
  | zero => exact ⟨h.nonneg, h.memLp.mono_measure hm, (eLpNorm_mono_measure (f := u) hm).trans h.norm_le⟩
  | succ n ih =>
    obtain ⟨hC, hu, hnu, d, hd, hid⟩ := h
    exact ⟨hC, hu.mono_measure hm, (eLpNorm_mono_measure (f := u) hm).trans hnu, d,
      fun i ↦ ih (hd i), fun i ↦ restrict_weak_derivative (stdOrthonormalBasis ℝ E i) hVU (hid i)⟩

theorem HasL2WeakJet.congr {U : TopologicalSpace.Opens E} {n : ℕ}
    {u w : E → ℝ} {C : ℝ} (hu : HasL2WeakJet U n u C) (huw : u =ᵐ[volume.restrict U] w) :
    HasL2WeakJet U n w C := by
  have hw : MemLp w 2 (volume.restrict U) := (memLp_congr_ae huw).mp hu.memLp
  have hn : eLpNorm w 2 (volume.restrict U) ≤ ENNReal.ofReal C := by
    rw [← eLpNorm_congr_ae huw]
    exact hu.norm_le
  cases n with
  | zero => exact ⟨hu.nonneg, hw, hn⟩
  | succ n =>
    obtain ⟨hC, _hu, _hnu, d, hd, hid⟩ := hu
    refine ⟨hC, hw, hn, d, hd, ?_⟩
    intro i ψ
    have heq : (∫ x in U, w x * fderiv ℝ (ψ : E → ℝ) x (stdOrthonormalBasis ℝ E i)) =
        ∫ x in U, u x * fderiv ℝ (ψ : E → ℝ) x (stdOrthonormalBasis ℝ E i) := by
      apply integral_congr_ae
      filter_upwards [huw] with x hx
      rw [hx]
    rw [heq]
    exact hid i ψ

theorem HasL2WeakJet.down {U : TopologicalSpace.Opens E} {n m : ℕ}
    {u : E → ℝ} {C : ℝ} (h : HasL2WeakJet U m u C) (hnm : n ≤ m) : HasL2WeakJet U n u C := by
  induction n generalizing m u with
  | zero => exact ⟨h.nonneg, h.memLp, h.norm_le⟩
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      obtain ⟨hC, hu, hnu, d, hd, hid⟩ := h
      exact ⟨hC, hu, hnu, d, fun i ↦ ih (hd i) (by omega), hid⟩

/-- Extract actual ordered weak derivatives. A new basis derivative is prepended
at the front of the word, so the order agrees with `Fin.cons`. -/
theorem exists_ordered_weak_derivatives_of_hasL2WeakJet
    {U : TopologicalSpace.Opens E} {n : ℕ} {u : E → ℝ} {C : ℝ}
    (hu : HasL2WeakJet U n u C) :
    ∃ J : List (Fin (Module.finrank ℝ E)) → E → ℝ,
      J [] = u ∧
      (∀ σ, σ.length ≤ n → HasL2WeakJet U (n - σ.length) (J σ) C) ∧
      ∀ σ, σ.length < n → ∀ (i : Fin (Module.finrank ℝ E)) (ψ : TestFunction U ℝ ⊤),
        (∫ x in U, J σ x * fderiv ℝ (ψ : E → ℝ) x (stdOrthonormalBasis ℝ E i)) =
          -(∫ x in U, J (i :: σ) x * ψ x) := by
  induction n generalizing u with
  | zero =>
    refine ⟨fun _ ↦ u, rfl, fun σ hσ ↦ ?_, ?_⟩
    · simpa using hu
    · intro σ hσ
      omega
  | succ n ih =>
    obtain ⟨hC, hu, hnu, d, hd, hid⟩ := hu
    choose j hj₀ hj hjD using fun i ↦ ih (hd i)
    let J : List (Fin (Module.finrank ℝ E)) → E → ℝ := fun σ ↦
      match σ with
      | [] => u
      | i :: τ => j ((i :: τ).getLast (by simp)) (i :: τ).dropLast
    refine ⟨J, rfl, ?_, ?_⟩
    · intro σ hσ
      cases σ with
      | nil => exact ⟨hC, hu, hnu, d, hd, hid⟩
      | cons i τ =>
        have hlen : (i :: τ).dropLast.length ≤ n := by simp only [List.length_dropLast, List.length_cons] at *; omega
        have ht := hj ((i :: τ).getLast (by simp)) (i :: τ).dropLast hlen
        simpa only [J, List.length_dropLast, List.length_cons, Nat.add_sub_cancel, Nat.add_sub_add_right] using ht
    · intro σ hσ i ψ
      cases σ with
      | nil =>
        simpa only [J, List.getLast_singleton, List.dropLast_singleton, hj₀] using hid i ψ
      | cons a τ =>
        have hlen : (a :: τ).dropLast.length < n := by simp only [List.length_dropLast, List.length_cons] at *; omega
        have ht := hjD ((a :: τ).getLast (by simp)) (a :: τ).dropLast hlen i ψ
        simpa only [J, List.getLast_cons_cons, List.dropLast_cons_cons] using ht

end CriticalPoint
