module

public import CriticalPoint.Geometry.Surface
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Tactic

/-!
# Compact-test convergence gives genuine weak L3/2 convergence

For real functions on the actual Euclidean plane with canonical Lebesgue
measure, a uniform L3/2 bound and convergence against every smooth compactly
supported test imply convergence against every L3 function. Both the sequence
and its proposed limit are actual measurable L3/2 functions; no representation
of an abstract weak limit, finite volume, or additional subsequence is assumed.

This is the fixed-exponent density step in Gu–Yau, *Critical Points on Generic
Surfaces*, Propositions 4.4 and 4.5. There smooth-test distributional identities
identify the limit of locally bounded gradients or divergences before pairing
with moving strongly L3 scalar factors.

The native continuous bilinear Hölder pairing turns each sequence member into
a continuous linear functional on L3. Their operator norms have a common bound,
so the functionals are equicontinuous and the set of tests with convergent
pairings is closed. Mathlib's density of smooth compactly supported functions
in L3 then gives the result. All transfers between functions and native Lp
classes use their almost-everywhere equal representatives.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology ContDiff

noncomputable section
namespace CriticalPoint

private instance : Fact ((1 : ℝ≥0∞) ≤ 3/2) := ⟨by
  rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]
  norm_num⟩

private instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩

private instance : ENNReal.HolderConjugate (3/2) 3 := by
  constructor
  rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv
    (Or.inr (by norm_num)) (Or.inr (by norm_num)), inv_inv, inv_one]
  calc
    (2 : ℝ≥0∞) * 3⁻¹ + 3⁻¹ = (2+1) * 3⁻¹ := by rw [add_mul, one_mul]
    _ = 1 := by
      rw [show (2+1 : ℝ≥0∞) = 3 by norm_num]
      exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

/-- A uniform native L3/2 bound upgrades convergence on actual compact smooth
plane tests to convergence on every actual L3 test. -/
theorem tendsto_integral_mul_of_compact_test_limit
    {fSeq : ℕ → Plane → ℝ} {f : Plane → ℝ} {C : ℝ}
    (hfSeq : ∀ n, MemLp (fSeq n) (3/2) volume) (hf : MemLp f (3/2) volume)
    (hbound : ∀ n, eLpNorm (fSeq n) (3/2) volume ≤ ENNReal.ofReal C)
    (htest : ∀ ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤,
      Tendsto (fun n ↦ ∫ z, fSeq n z * ψ z) atTop (𝓝 (∫ z, f z * ψ z)))
    {φ : Plane → ℝ} (hφ : MemLp φ 3 volume) :
    Tendsto (fun n ↦ ∫ z, fSeq n z * φ z) atTop (𝓝 (∫ z, f z * φ z)) := by
  let B : Lp ℝ (3/2) (volume : Measure Plane) →L[ℝ] Lp ℝ 3 volume →L[ℝ] ℝ :=
    (ContinuousLinearMap.mul ℝ ℝ).lpPairing volume (3/2) 3
  let Lseq (n : ℕ) : Lp ℝ 3 (volume : Measure Plane) →L[ℝ] ℝ := B ((hfSeq n).toLp (fSeq n))
  let L : Lp ℝ 3 (volume : Measure Plane) →L[ℝ] ℝ := B (hf.toLp f)
  have hpairSeq (n : ℕ) (a : Lp ℝ 3 (volume : Measure Plane)) :
      Lseq n a = ∫ z, fSeq n z * a z := by
    rw [show Lseq n a = B ((hfSeq n).toLp (fSeq n)) a from rfl]
    rw [show B = (ContinuousLinearMap.mul ℝ ℝ).lpPairing volume (3/2) 3 from rfl,
      ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [(hfSeq n).coeFn_toLp] with z hz
    simp only [ContinuousLinearMap.mul_apply', hz]
  have hpair (a : Lp ℝ 3 (volume : Measure Plane)) : L a = ∫ z, f z * a z := by
    rw [show L a = B (hf.toLp f) a from rfl]
    rw [show B = (ContinuousLinearMap.mul ℝ ℝ).lpPairing volume (3/2) 3 from rfl,
      ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with z hz
    simp only [ContinuousLinearMap.mul_apply', hz]
  let K : ℝ≥0 := ‖B‖₊ * C.toNNReal
  have hnorm (n : ℕ) : ‖Lseq n‖ ≤ (K : ℝ) := by
    have hn := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbound n)
    have hn' : ‖(hfSeq n).toLp (fSeq n)‖ ≤ (C.toNNReal : ℝ) := by
      simpa only [Lp.norm_toLp, ENNReal.toReal_ofReal', Real.coe_toNNReal'] using hn
    exact (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left hn' (norm_nonneg B))
  have heq : Equicontinuous (fun n (a : Lp ℝ 3 (volume : Measure Plane)) ↦ Lseq n a) := by
    apply (LipschitzWith.uniformEquicontinuous _ K
      (fun n ↦ (Lseq n).lipschitzWith.weaken ?_)).equicontinuous
    exact_mod_cast hnorm n
  have hc : IsClosed {a : Lp ℝ 3 (volume : Measure Plane) |
      Tendsto (fun n ↦ Lseq n a) atTop (𝓝 (L a))} :=
    heq.isClosed_setOfPred_tendsto L.continuous
  have hd : {a : Lp ℝ 3 (volume : Measure Plane) | ∃ ψ : Plane → ℝ,
      a =ᵐ[volume] ψ ∧ HasCompactSupport ψ ∧ ContDiff ℝ ∞ ψ} ⊆
      {a : Lp ℝ 3 (volume : Measure Plane) | Tendsto (fun n ↦ Lseq n a) atTop (𝓝 (L a))} := by
    rintro a ⟨ψ, haψ, hψc, hψ⟩
    let Ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤ :=
      ⟨ψ, hψ, hψc, subset_univ _⟩
    have hs (n : ℕ) : Lseq n a = ∫ z, fSeq n z * Ψ z := by
      rw [hpairSeq]
      exact integral_congr_ae (haψ.mono (fun z hz ↦ congrArg (fSeq n z * ·) hz))
    have hl : L a = ∫ z, f z * Ψ z := by
      rw [hpair]
      exact integral_congr_ae (haψ.mono (fun z hz ↦ congrArg (f z * ·) hz))
    change Tendsto (fun n ↦ Lseq n a) atTop (𝓝 (L a))
    simpa only [hs, hl] using htest Ψ
  have hall (a : Lp ℝ 3 (volume : Measure Plane)) :
      Tendsto (fun n ↦ Lseq n a) atTop (𝓝 (L a)) :=
    (hc.closure_subset_iff.mpr hd) (Lp.dense_hasCompactSupport_contDiff (by norm_num) a)
  have hs (n : ℕ) : Lseq n (hφ.toLp φ) = ∫ z, fSeq n z * φ z := by
    rw [hpairSeq]
    exact integral_congr_ae (hφ.coeFn_toLp.mono (fun z hz ↦ congrArg (fSeq n z * ·) hz))
  have hl : L (hφ.toLp φ) = ∫ z, f z * φ z := by
    rw [hpair]
    exact integral_congr_ae (hφ.coeFn_toLp.mono (fun z hz ↦ congrArg (f z * ·) hz))
  simpa only [hs, hl] using hall (hφ.toLp φ)

end CriticalPoint
