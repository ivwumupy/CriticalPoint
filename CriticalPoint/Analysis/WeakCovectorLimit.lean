module

public import CriticalPoint.Analysis.L3TestWeakLimit
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Weak covector limits from strong scalar convergence

An integrable scalar sequence with genuine distributional covector derivatives,
a uniform L3/2 derivative bound, and strong L1 scalar convergence has its entire
covector sequence converging weakly against every L3 test to the derivative of
the scalar limit. No smoothness of the scalar sequence is required.

Compact smooth tests first identify the limit by integration by parts. The
proved L3 test-density theorem upgrades these identities to all L3 tests.
-/

public section
open Filter MeasureTheory Set
open scoped Topology ENNReal ContDiff
noncomputable section
namespace CriticalPoint

private theorem tendsto_integral_mul_of_L1
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (w : ℕ → α → ℝ) (u a : α → ℝ) (hw : ∀ n, Integrable (w n) μ)
    (ha : AEStronglyMeasurable a μ) {C : ℝ} (hC : ∀ x, ‖a x‖ ≤ C)
    (hlim : Tendsto (fun n ↦ eLpNorm (w n - u) 1 μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, w n x * a x ∂μ) atTop (𝓝 (∫ x, u x * a x ∂μ)) := by
  have hmajor : Tendsto (fun n ↦ ENNReal.ofReal C * eLpNorm (w n - u) 1 μ) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) hlim
      (Or.inr ENNReal.ofReal_ne_top)
  apply tendsto_integral_of_L1' (fun x ↦ u x * a x)
    (Eventually.of_forall fun n ↦ (hw n).mul_bdd ha (Eventually.of_forall hC))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmajor (fun _ ↦ bot_le)
  intro n
  have hu : Integrable u μ := by
    obtain ⟨n, hn⟩ := ((tendsto_order.1 hlim).2 1 zero_lt_one).exists
    have hsub : MemLp (w n - u) 1 μ := hn.trans (by norm_num : (1 : ℝ≥0∞) < (∞ : ℝ≥0∞))
    have heq : u = w n - (w n - u) := by abel
    rw [heq]
    exact (hw n).sub (memLp_one_iff_integrable.mp hsub)
  have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (((hw n).aestronglyMeasurable.sub hu.aestronglyMeasurable).mul ha)
    (g := w n - u) (c := C) (p := 1)
    (Eventually.of_forall fun x ↦ by
      change ‖(w n x - u x) * a x‖ ≤ C * ‖w n x - u x‖
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))
  change eLpNorm ((fun x ↦ w n x * a x) - (fun x ↦ u x * a x)) 1 μ ≤ _
  convert h using 1
  congr 1
  funext x
  simp only [Pi.sub_apply, Pi.mul_apply]
  ring


theorem weak_covector_components_of_strong_L1
    (w : ℕ → Plane → ℝ) (f : Plane → ℝ)
    (dseq : ℕ → Plane → Plane →L[ℝ] ℝ) (G : Plane → Plane)
    (hw : ∀ n, Integrable (w n) volume)
    (hweak : ∀ (n : ℕ) (a : Plane)
      (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤),
      (∫ z, w n z * fderiv ℝ (ψ : Plane → ℝ) z a) =
        -(∫ z, dseq n z a * ψ z))
    {B : ℝ≥0∞} (hB : B < (∞ : ℝ≥0∞))
    (hbound : ∀ n, eLpNorm (dseq n) (3 / 2) volume ≤ B)
    (hlim : Tendsto (fun n ↦ eLpNorm (w n - f) 1 volume) atTop (𝓝 0))
    (hG : MemLp G (3 / 2) volume)
    (hgrad : ∀ (a : Plane) (ψ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤),
      (∫ z, f z * fderiv ℝ (ψ : Plane → ℝ) z a) =
        -(∫ z, inner ℝ (G z) a * ψ z)) (i : Fin 2) :
    (∀ n, MemLp (fun z ↦ dseq n z (EuclideanSpace.single i 1)) (3/2) volume) ∧
    (∀ n, eLpNorm (fun z ↦ dseq n z (EuclideanSpace.single i 1)) (3/2) volume ≤ B) ∧
    ∀ φ : Plane → ℝ, MemLp φ 3 volume →
      Tendsto (fun n ↦ ∫ z, dseq n z (EuclideanSpace.single i 1) * φ z) atTop
        (𝓝 (∫ z, inner ℝ (G z) (EuclideanSpace.single i 1) * φ z)) := by
  let a : Plane := EuclideanSpace.single i 1
  let d (n : ℕ) (z : Plane) : ℝ := dseq n z a
  have ha : ‖a‖ = 1 := by simp [a]
  have hd (n : ℕ) : MemLp (d n) (3/2) volume := by
    have hdn : MemLp (dseq n) (3/2) volume := (hbound n).trans_lt hB
    exact hdn.continuousLinearMap_comp (ContinuousLinearMap.apply ℝ ℝ a)
  have hdBound (n : ℕ) : eLpNorm (d n) (3/2) volume ≤ B := by
    apply le_trans _ (hbound n)
    apply eLpNorm_mono_ae (hd n).aestronglyMeasurable
    exact Eventually.of_forall fun z ↦ by
      simpa only [d, ha, mul_one] using (dseq n z).le_opNorm a
  refine ⟨hd, hdBound, fun φ hφ ↦ ?_⟩
  apply tendsto_integral_mul_of_compact_test_limit hd (hG.inner_const a)
    (C := B.toReal) (fun n ↦ by simpa only [ENNReal.ofReal_toReal hB.ne] using hdBound n) _ hφ
  intro ψ
  have hcont : Continuous (fun z ↦ fderiv ℝ (ψ : Plane → ℝ) z a) :=
    (ψ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨C, hC⟩ := (ψ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) a).exists_bound_of_continuous hcont
  have hh := (tendsto_integral_mul_of_L1 w f _
    hw
    hcont.aestronglyMeasurable hC hlim).neg
  simpa only [hweak _ a ψ, hgrad a ψ, neg_neg] using hh


end CriticalPoint
