module

import CriticalPoint.Analysis.EllipticWeakEquationDerivative
public import CriticalPoint.Analysis.WeakL2Jet
public import CriticalPoint.Analysis.DirectionalDerivativeBounds
import Mathlib.Tactic

/-!
# Quantitative multiplication of actual weak L2 jets

Multiplying an actual order-`n` L2 weak jet with common bound `C` by a smooth
coefficient whose native iterated derivatives through order `n` have norm at
most `M` gives a genuine order-`n` product jet with bound `2 ^ n * M * C`.
The bound is independent of the original scalar field. The recursive-bound
companion is useful after fixing unit basis directions.

The proof first bounds the actual scalar L2 product by its pointwise coefficient
bound. At each inductive step the genuine weak product rule gives
`D_i(cu) = (D_i c)u + c(D_i u)`. Native derivative contraction preserves the
coefficient bound in each unit basis direction, the preceding jets lose one
order, and addition doubles the common bound. The actual compact-test product
identity and all L2 memberships are proved inputs, rather than extra derivative
or regularity premises supplied for the conclusion.

This is coefficient and cutoff calculus for the local elliptic bootstrap and
Sobolev bridge in the surface regularity underlying Gu–Yau,
`critical-points.pdf`, Theorem 1.2. Elliptic estimates producing jets are separate.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

namespace CriticalPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem bounded_mul_L2 {U : TopologicalSpace.Opens E} {c u : E → ℝ} {M C : ℝ}
    (hc : ContDiffOn ℝ ∞ c (U : Set E)) (hM : 0 ≤ M) (_hC : 0 ≤ C)
    (hb : ∀ x ∈ (U : Set E), ‖c x‖ ≤ M)
    (hu : MemLp u 2 (volume.restrict U))
    (hnu : eLpNorm u 2 (volume.restrict U) ≤ ENNReal.ofReal C) :
    MemLp (c * u) 2 (volume.restrict U) ∧
      eLpNorm (c * u) 2 (volume.restrict U) ≤ ENNReal.ofReal (M * C) := by
  have hcm : AEStronglyMeasurable c (volume.restrict U) :=
    hc.continuousOn.aestronglyMeasurable U.isOpen.measurableSet
  have hle : ∀ᵐ x ∂(volume.restrict U), ‖c x * u x‖ ≤ M * ‖u x‖ := by
    filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb x hx) (norm_nonneg _)
  refine ⟨hu.of_le_mul (hcm.mul hu.aestronglyMeasurable) hle, ?_⟩
  apply (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hcm.mul hu.aestronglyMeasurable) hle 2).trans
  rw [ENNReal.ofReal_mul hM]
  gcongr

theorem HasL2WeakJet.smooth_mul
    {U : TopologicalSpace.Opens E} {n : ℕ} {c u : E → ℝ} {M C : ℝ}
    (hc : ContDiffOn ℝ ∞ c (U : Set E)) (hM : 0 ≤ M)
    (hb : HasBoundedDirectionalDerivatives (U : Set E) (stdOrthonormalBasis ℝ E) n c M)
    (hu : HasL2WeakJet U n u C) :
    HasL2WeakJet U n (c * u) (2 ^ n * M * C) := by
  induction n generalizing c u with
  | zero =>
    have hh := bounded_mul_L2 hc hM hu.nonneg hb hu.memLp hu.norm_le
    simpa only [pow_zero, one_mul] using
      (show HasL2WeakJet U 0 (c * u) (M * C) from ⟨mul_nonneg hM hu.nonneg, hh.1, hh.2⟩)
  | succ n ih =>
    have hh := bounded_mul_L2 hc hM hu.nonneg hb.1 hu.memLp hu.norm_le
    have hfac : M * C ≤ 2 ^ (n + 1) * M * C := by
      have hp : (1 : ℝ) ≤ 2 ^ (n + 1) := one_le_pow₀ (by norm_num)
      nlinarith [mul_nonneg hM hu.nonneg]
    obtain ⟨hC, hu, hnu, d, hd, hid⟩ := hu
    have hbdown : HasBoundedDirectionalDerivatives (U : Set E) (stdOrthonormalBasis ℝ E) n c M := by
      clear ih hh hfac d hd hid hu hnu hC hc
      induction n generalizing c with
      | zero => exact hb.1
      | succ n ihn => exact ⟨hb.1, fun i ↦ ihn (hb.2 i)⟩
    have hcD : ContDiffOn ℝ ∞ (fderiv ℝ c) (U : Set E) := hc.fderiv_of_isOpen U.isOpen (by simp)
    refine ⟨by positivity, hh.1, hh.2.trans (ENNReal.ofReal_le_ofReal hfac),
      fun i ↦ (fun x ↦ fderiv ℝ c x (stdOrthonormalBasis ℝ E i) * u x) + c * d i,
      ?_, ?_⟩
    · intro i
      have huall : HasL2WeakJet U (n + 1) u C := ⟨hC, hu, hnu, d, hd, hid⟩
      have h₁ := ih (hcD.clm_apply contDiffOn_const) (hb.2 i)
        (huall.down (show n ≤ n + 1 by omega))
      have h₂ := ih hc hbdown (hd i)
      have hsum := h₁.add h₂
      convert hsum using 1
      ring
    · intro i ψ
      exact weak_derivative_smooth_mul hu (hd i).memLp (stdOrthonormalBasis ℝ E i) (hid i) hc ψ

theorem HasL2WeakJet.smooth_mul_of_iteratedFDeriv
    {U : TopologicalSpace.Opens E} {n : ℕ} {c u : E → ℝ} {M C : ℝ}
    (hu : HasL2WeakJet U n u C) (hc : ContDiffOn ℝ ∞ c (U : Set E))
    (hM : 0 ≤ M)
    (hb : ∀ k ≤ n, ∀ x ∈ (U : Set E), ‖iteratedFDeriv ℝ k c x‖ ≤ M) :
    HasL2WeakJet U n (c * u) (2 ^ n * M * C) := by
  apply HasL2WeakJet.smooth_mul hc hM _ hu
  exact hasBoundedDirectionalDerivatives_of_iteratedFDeriv U.isOpen
    (fun i ↦ ((stdOrthonormalBasis ℝ E).norm_eq_one i).le) hc hb

end CriticalPoint
