module

public import CriticalPoint.Geometry.Surface
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity


/-!
# The fixed L3 compact-test dual bound

For an actual real L3/2 scalar on the native model plane with its original
Lebesgue volume, suppose every native whole-plane compact smooth scalar test
has pairing bounded by C times its genuine L3 norm, with C nonnegative. Then
the original scalar's actual L3/2 norm is at most exactly C. No compact support,
higher integrability, approximation, or duality estimate is assumed for the
original scalar. Only this fixed 3/2 versus 3 endpoint is proved publicly.

This is the elementary dual endpoint for the localized tensor-component estimate
in Gu–Yau, `critical-points.pdf`, Proposition 3.6, after the actual smooth tensor
test and divergence estimate have provided the compact-test bound. Geometric
chart tests and the prior L3/2 membership of the actual localized component are
separate inputs; no geometric compactness or replacement tensor norm is used.

The native smooth compact-support density theorem at exponent 3 makes the set
of genuine compact tests dense in the original L3 space. Native Hölder pairing
is continuous for this exact conjugate pair, so the closed norm inequality
extends to every actual L3 function; the integrals are genuine integrable
pairings. The norming function f/sqrt(|f|), zero at zero and equal to
sign(f)*sqrt(|f|), belongs to L3. Native norm-power identities identify its L3
norm with sqrt(||f||3/2), and its actual pairing with
||f||3/2*sqrt(||f||3/2). Cancellation for a positive norm gives the exact constant;
the zero case is handled separately. No new density or general Lp duality
framework is constructed.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff
noncomputable section
namespace CriticalPoint

private theorem l3_test_holder : ENNReal.HolderConjugate (3/2) 3 := by
  constructor
  rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv
    (Or.inr (by norm_num)) (Or.inr (by norm_num)), inv_inv, inv_one]
  calc
    (2 : ℝ≥0∞) * 3⁻¹ + 3⁻¹ = (2+1) * 3⁻¹ := by rw [add_mul, one_mul]
    _ = 1 := by
      rw [show (2+1 : ℝ≥0∞) = 3 by norm_num]
      exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

private theorem l3_test_extend {f : Plane → ℝ} {C : ℝ}
    (hf : MemLp f (3/2) volume)
    (htest : ∀ ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤,
      |∫ x, f x * ψ x| ≤ C * (eLpNorm (ψ : Plane → ℝ) 3 volume).toReal)
    {h : Plane → ℝ} (hh : MemLp h 3 volume) :
    |∫ x, f x * h x| ≤ C * (eLpNorm h 3 volume).toReal := by
  have := l3_test_holder
  have : Fact ((1 : ℝ≥0∞) ≤ 3/2) := ⟨ENNReal.HolderConjugate.one_le (3/2) 3⟩
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  let L : Lp ℝ 3 (volume : Measure Plane) →L[ℝ] ℝ :=
    (ContinuousLinearMap.mul ℝ ℝ).lpPairing volume (3/2) 3 (hf.toLp f)
  have heq (u : Lp ℝ 3 (volume : Measure Plane)) : L u = ∫ x, f x * u x := by
    rw [show L u = (ContinuousLinearMap.mul ℝ ℝ).lpPairing volume (3/2) 3 (hf.toLp f) u from rfl,
      ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    simp only [ContinuousLinearMap.mul_apply', hx]
  have hclosed : IsClosed {u : Lp ℝ 3 (volume : Measure Plane) | ‖L u‖ ≤ C * ‖u‖} :=
    isClosed_le L.continuous.norm (continuous_const.mul continuous_norm)
  have hsub : {u : Lp ℝ 3 (volume : Measure Plane) | ∃ g : Plane → ℝ,
      u =ᵐ[volume] g ∧ HasCompactSupport g ∧ ContDiff ℝ ∞ g} ⊆
      {u : Lp ℝ 3 (volume : Measure Plane) | ‖L u‖ ≤ C * ‖u‖} := by
    rintro u ⟨g, hug, hgcompact, hgsmooth⟩
    let ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤ :=
      ⟨g, hgsmooth, hgcompact, subset_univ _⟩
    have hpair : L u = ∫ x, f x * ψ x := by
      rw [heq]
      exact integral_congr_ae (hug.mono (fun x hx ↦ congrArg (fun t ↦ f x * t) hx))
    have hnorm : (eLpNorm (ψ : Plane → ℝ) 3 volume).toReal = ‖u‖ := by
      rw [Lp.norm_def, eLpNorm_congr_ae hug]
      rfl
    change ‖L u‖ ≤ C * ‖u‖
    rw [hpair, Real.norm_eq_abs, ← hnorm]
    exact htest ψ
  have hall (u : Lp ℝ 3 (volume : Measure Plane)) : ‖L u‖ ≤ C * ‖u‖ :=
    (hclosed.closure_subset_iff.mpr hsub) (Lp.dense_hasCompactSupport_contDiff (by norm_num) u)
  have hpair : L (hh.toLp h) = ∫ x, f x * h x := by
    rw [heq]
    exact integral_congr_ae (hh.coeFn_toLp.mono (fun x hx ↦ congrArg (fun t ↦ f x * t) hx))
  have hnorm : ‖hh.toLp h‖ = (eLpNorm h 3 volume).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae hh.coeFn_toLp]
  simpa only [hpair, hnorm, Real.norm_eq_abs] using hall (hh.toLp h)


private theorem l3_optimal_norm (a : ℝ) :
    ‖a / Real.sqrt ‖a‖‖ = Real.sqrt ‖a‖ := by
  rw [norm_div, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  by_cases ha : ‖a‖ = 0
  · simp [ha]
  · apply (div_eq_iff (Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne (norm_nonneg _) (Ne.symm ha)))).2
    nlinarith [Real.sq_sqrt (norm_nonneg a)]

private theorem l3_optimal_pair (a : ℝ) :
    a * (a / Real.sqrt ‖a‖) = ‖a‖ ^ (3/2 : ℝ) := by
  by_cases ha : a = 0
  · simp [ha]
  have hn : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hs : Real.sqrt ‖a‖ ≠ 0 := Real.sqrt_ne_zero'.mpr hn
  calc
    _ = a ^ 2 / Real.sqrt ‖a‖ := by ring
    _ = ‖a‖ ^ 2 / Real.sqrt ‖a‖ := by rw [Real.norm_eq_abs, sq_abs]
    _ = ‖a‖ * Real.sqrt ‖a‖ := by
      apply (div_eq_iff hs).2
      nlinarith [Real.sq_sqrt (norm_nonneg a)]
    _ = ‖a‖ ^ (3/2 : ℝ) := by
      rw [show (3/2 : ℝ) = 1 + 1/2 by norm_num, Real.rpow_add hn, Real.rpow_one,
        ← Real.sqrt_eq_rpow]

private theorem l3_optimal_data {f : Plane → ℝ} (hf : MemLp f (3/2) volume) :
    let h : Plane → ℝ := fun x ↦ f x / Real.sqrt ‖f x‖
    MemLp h 3 volume ∧
      (eLpNorm h 3 volume).toReal = Real.sqrt (eLpNorm f (3/2) volume).toReal ∧
      (∫ x, f x * h x) = (eLpNorm f (3/2) volume).toReal *
        Real.sqrt (eLpNorm f (3/2) volume).toReal := by
  let h : Plane → ℝ := fun x ↦ f x / Real.sqrt ‖f x‖
  have hh : AEStronglyMeasurable h volume :=
    (hf.aestronglyMeasurable.aemeasurable.div
      (Real.continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable.norm).aemeasurable).aestronglyMeasurable
  have hs : AEStronglyMeasurable (fun x ↦ ‖f x‖ ^ (1/2 : ℝ)) volume := by
    simpa only [Real.sqrt_eq_rpow] using
      Real.continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable.norm
  have he : eLpNorm h 3 volume = eLpNorm f (3/2) volume ^ (1/2 : ℝ) := by
    calc
      _ = eLpNorm (fun x ↦ ‖f x‖ ^ (1/2 : ℝ)) 3 volume := by
        apply eLpNorm_congr_norm_ae hh hs
        filter_upwards [] with x
        rw [l3_optimal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Real.sqrt_eq_rpow]
      _ = _ := by
        have h := eLpNorm_norm_rpow (p := (3 : ℝ≥0∞)) f hf.aestronglyMeasurable
          (by norm_num : (0 : ℝ) < 1/2)
        have hhalf : ENNReal.ofReal (1/2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
          rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat, one_div]
        rw [hhalf] at h
        simpa only [div_eq_mul_inv] using h
  have hmem : MemLp h 3 volume := by
    rw [memLp_iff, he]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hf.eLpNorm_ne_top
  refine ⟨hmem, ?_, ?_⟩
  · rw [he, ← ENNReal.toReal_rpow, Real.sqrt_eq_rpow]
  · let I : ℝ := ∫ x, ‖f x‖ ^ (3/2 : ℝ)
    have hI : 0 ≤ I := integral_nonneg (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    have hN : (eLpNorm f (3/2) volume).toReal = I ^ (2/3 : ℝ) := by
      rw [MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num : (3/2 : ℝ≥0∞) ≠ 0)
        (ENNReal.div_ne_top (by norm_num) (by norm_num)) hf]
      norm_num only [ENNReal.toReal_div, ENNReal.toReal_ofNat]
      rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg (fun _ ↦ by positivity)) _)]
    have hIN : I = (eLpNorm f (3/2) volume).toReal ^ (3/2 : ℝ) := by
      rw [hN, ← Real.rpow_mul hI]
      norm_num
    have hprod (a : ℝ) (ha : 0 ≤ a) : a ^ (3/2 : ℝ) = a * Real.sqrt a := by
      by_cases hz : a = 0
      · simp [hz]
      · rw [show (3/2 : ℝ) = 1 + 1/2 by norm_num,
          Real.rpow_add (lt_of_le_of_ne ha (Ne.symm hz)), Real.rpow_one, ← Real.sqrt_eq_rpow]
    calc
      (∫ x, f x * h x) = I := by
        apply integral_congr_ae
        exact ae_of_all _ (fun x ↦ l3_optimal_pair (f x))
      _ = _ := hIN.trans (hprod _ ENNReal.toReal_nonneg)


/-- A genuine native compact smooth L3 test bound controls the actual L3/2 norm,
with exactly the same constant. No support condition on the original scalar is
needed. -/
theorem eLpNorm_threeHalves_le_of_compact_test_bound
    {f : Plane → ℝ} {C : ℝ} (hf : MemLp f (3/2) volume) (hC : 0 ≤ C)
    (htest : ∀ ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤,
      |∫ x, f x * ψ x| ≤ C * (eLpNorm (ψ : Plane → ℝ) 3 volume).toReal) :
    eLpNorm f (3/2) volume ≤ ENNReal.ofReal C := by
  obtain ⟨hh, hnorm, hpair⟩ := l3_optimal_data hf
  have hbound := l3_test_extend hf htest hh
  rw [hpair, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (Real.sqrt_nonneg _)), hnorm] at hbound
  have hN : (eLpNorm f (3/2) volume).toReal ≤ C := by
    by_cases hz : (eLpNorm f (3/2) volume).toReal = 0
    · simpa only [hz] using hC
    · exact (mul_le_mul_iff_left₀ (Real.sqrt_pos_of_pos (lt_of_le_of_ne ENNReal.toReal_nonneg
        (Ne.symm hz)))).mp hbound
  apply (ENNReal.toReal_le_toReal hf.eLpNorm_ne_top ENNReal.ofReal_ne_top).mp
  simpa only [ENNReal.toReal_ofReal hC] using hN

end CriticalPoint
