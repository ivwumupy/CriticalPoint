module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Measure domination from nonnegative smooth tests

A finite measure on ℝ is bounded by a nonnegative constant times Lebesgue volume
if this bound holds after integration against every nonnegative, compactly
supported C∞ real function. This analytic transfer is used to extend the smooth
weighted energy estimate to arbitrary measurable nonnegative weights in
Gu–Yau, `critical-points.pdf`, p. 4, Proposition 2.3 / equation (2.9).

For a compact set K inside an open set U, intersect U with an open neighborhood
of K having compact closure. The smooth cutoff theorem supplies a compactly
supported function valued in [0,1], equal to one on K and zero outside U.
Integral comparison and the smooth-test hypothesis bound μ(K) by C vol(U).
Outer regularity of C vol gives the bound on K; inner regularity of the finite
measure μ extends it to every measurable set. The comparisons use extended
nonnegative reals, including when C = 0 or the target set has infinite volume.
-/

public section

open Set MeasureTheory
open scoped ENNReal ContDiff

namespace CriticalPoint

/-- Bounds against all nonnegative compactly supported smooth tests imply
domination of a finite real measure by the same multiple of Lebesgue volume. -/
theorem measure_le_smul_volume_of_smooth_tests
    (μ : Measure ℝ) [IsFiniteMeasure μ] (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      (∀ t, 0 ≤ f t) → (∫ t, f t ∂μ) ≤ C * ∫ t, f t) :
    μ ≤ ENNReal.ofReal C • (volume : Measure ℝ) := by
  let ν : Measure ℝ := ENNReal.ofReal C • volume
  let : ν.OuterRegular := Measure.OuterRegular.smul volume ENNReal.ofReal_ne_top
  have hcompact (K : Set ℝ) (hK : IsCompact K) : μ K ≤ ν K := by
    rw [Set.measure_eq_iInf_isOpen K ν]
    refine le_iInf fun U => le_iInf fun hKU => le_iInf fun hU => ?_
    obtain ⟨V, hV, hKV, hVc⟩ := exists_isOpen_superset_and_isCompact_closure hK
    obtain ⟨f, hf, hfrange, hfsupport, hfone⟩ :=
      exists_contDiff_support_eq_eq_one_iff (n := ⊤) (hU.inter hV) hK.isClosed
        (subset_inter hKU hKV)
    have hfcompact : HasCompactSupport f := by
      change IsCompact (closure (Function.support f))
      rw [hfsupport]
      exact hVc.of_isClosed_subset isClosed_closure (closure_mono inter_subset_right)
    have hfnn (t : ℝ) : 0 ≤ f t := (hfrange (mem_range_self t)).1
    have hfint : Integrable f μ := hf.continuous.integrable_of_hasCompactSupport hfcompact
    calc
      μ K ≤ ENNReal.ofReal (∫ t, f t ∂μ) :=
        hfint.measure_le_integral (Filter.Eventually.of_forall hfnn)
          (fun t ht => ((hfone t).mp ht).ge)
      _ ≤ ENNReal.ofReal (C * ∫ t, f t) :=
        ENNReal.ofReal_le_ofReal (h f hf hfcompact hfnn)
      _ = ENNReal.ofReal C * ENNReal.ofReal (∫ t, f t) := ENNReal.ofReal_mul hC
      _ ≤ ENNReal.ofReal C * volume U := by
        apply mul_le_mul_right
        apply integral_le_measure
        · intro t _
          exact (hfrange (mem_range_self t)).2
        · intro t ht
          have hzero : f t = 0 := by
            apply Function.notMem_support.mp
            rw [hfsupport]
            exact fun ht' => ht ht'.1
          exact hzero.le
      _ = ν U := by simp only [ν, Measure.smul_apply, smul_eq_mul]
  apply Measure.le_iff.mpr
  intro S hS
  rw [hS.measure_eq_iSup_isCompact μ]
  exact iSup_le fun K => iSup_le fun hKS => iSup_le fun hK =>
    (hcompact K hK).trans (measure_mono hKS)

end CriticalPoint
