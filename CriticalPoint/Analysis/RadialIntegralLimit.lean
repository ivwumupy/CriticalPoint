module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Weighted radial integral limit at a puncture

For 0 < a ≤ b, a continuous real weight ψ on [a,b], and a real function J
with right-hand limit A at zero, the Lebesgue interval integral of
ψ(t) J(r*t) tends to A times the interval integral of ψ, provided the actual
weighted products are interval integrable for all sufficiently small positive r.
Neither continuity nor measurability of J is assumed, and no all-r integrability,
sign condition on ψ/A, strict a<b, or nonzero-weight hypothesis is added.

A compact bound B≥1 on ‖ψ‖ and the genuine epsilon/delta right limit of J
control ψ(t)(J(r*t)-A) uniformly: 0<r<δ/b and a≤t≤b imply 0<r*t<δ.
Native uniform-zero convergence of interval integrals then gives an error
integral tending to zero. That native result itself needs no integrability;
identifying this error with the difference of the original integrals DOES.
The proof derives ψ's actual interval L1 from continuity and explicitly uses
the assumed eventual actual product L1 in integral_sub, before restoring the
constant term via integral_const_mul.

This elementary analytic step supports shrinking-annulus/Morse-flux excision
in the Gu–Yau development. An annular geometric bridge supplies the eventual
L1 hypothesis separately; no such bridge, global Stokes formula, or weighted
sequence bound is claimed here. All measures are the original real Lebesgue
measure, not a replacement or normalized measure.
-/

open Set Filter MeasureTheory
open scoped Topology Interval

noncomputable section
namespace CriticalPoint

private theorem radial_weighted_uniform_error (a b A : ℝ) (ψ J : ℝ → ℝ)
    (ha : 0 < a) (hab : a ≤ b) (hψ : ContinuousOn ψ (Icc a b))
    (hJ : Tendsto J (𝓝[>] (0 : ℝ)) (𝓝 A)) :
    TendstoUniformlyOn (fun r t : ℝ ↦ ψ t * (J (r * t) - A)) 0
      (𝓝[>] (0 : ℝ)) (Icc a b) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hψ.norm
  let B : ℝ := max C 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hbound : ∀ t ∈ Icc a b, ‖ψ t‖ ≤ B := by
    intro t ht
    exact (hC ⟨t, ht, rfl⟩).trans (le_max_left C 1)
  have hb : 0 < b := ha.trans_le hab
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hJδ⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp hJ (ε / B) (div_pos hε hB)
  filter_upwards [Ioo_mem_nhdsGT (div_pos hδ hb)] with r hr
  intro t ht
  have hrtpos : 0 < r * t := mul_pos hr.1 (ha.trans_le ht.1)
  have hrtlt : r * t < δ :=
    (mul_le_mul_of_nonneg_left ht.2 hr.1.le).trans_lt ((lt_div_iff₀ hb).mp hr.2)
  have hdist : dist (r * t) 0 < δ := by
    simpa only [Real.dist_eq, sub_zero, abs_of_pos hrtpos] using hrtlt
  have herr : ‖J (r * t) - A‖ < ε / B := by
    simpa only [dist_eq_norm] using hJδ hrtpos hdist
  simp only [Pi.zero_apply, dist_zero_left, norm_mul]
  calc
    ‖ψ t‖ * ‖J (r * t) - A‖ ≤ B * ‖J (r * t) - A‖ :=
      mul_le_mul_of_nonneg_right (hbound t ht) (norm_nonneg _)
    _ < B * (ε / B) := mul_lt_mul_of_pos_left herr hB
    _ = ε := by field_simp [hB.ne']

private theorem radial_subtraction_identity (a b A r : ℝ) (ψ J : ℝ → ℝ)
    (hψ : IntervalIntegrable ψ (volume : Measure ℝ) a b)
    (hInt : IntervalIntegrable (fun t ↦ ψ t * J (r * t)) (volume : Measure ℝ) a b) :
    (∫ t in a..b, ψ t * (J (r * t) - A)) =
      (∫ t in a..b, ψ t * J (r * t)) - A * (∫ t in a..b, ψ t) := by
  have hfun : (fun t : ℝ ↦ ψ t * (J (r * t) - A)) =
      fun t ↦ ψ t * J (r * t) - A * ψ t := by
    funext t
    ring
  rw [hfun, intervalIntegral.integral_sub hInt (hψ.const_mul A),
    intervalIntegral.integral_const_mul]

/-- The actual weighted radial Lebesgue integral tends to the puncture limit times
the weight integral, with only eventual weighted-product interval integrability. -/
public theorem tendsto_weighted_radial_integral (a b A : ℝ) (ψ J : ℝ → ℝ)
    (ha : 0 < a) (hab : a ≤ b) (hψ : ContinuousOn ψ (Icc a b))
    (hJ : Tendsto J (𝓝[>] (0 : ℝ)) (𝓝 A))
    (hInt : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      IntervalIntegrable (fun t ↦ ψ t * J (r * t)) (volume : Measure ℝ) a b) :
    Tendsto (fun r : ℝ ↦ ∫ t in a..b, ψ t * J (r * t))
      (𝓝[>] (0 : ℝ)) (𝓝 (A * ∫ t in a..b, ψ t)) := by
  have hunif : TendstoUniformlyOn (fun r t : ℝ ↦ ψ t * (J (r * t) - A)) 0
      (𝓝[>] (0 : ℝ)) (uIcc a b) := by
    simpa only [uIcc_of_le hab] using radial_weighted_uniform_error a b A ψ J ha hab hψ hJ
  have herror : Tendsto (fun r : ℝ ↦ ∫ t in a..b, ψ t * (J (r * t) - A))
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    hunif.tendsto_intervalIntegral_nhds_zero
  have hψInt : IntervalIntegrable ψ (volume : Measure ℝ) a b :=
    hψ.intervalIntegrable_of_Icc hab
  have hidentity : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      (∫ t in a..b, ψ t * (J (r * t) - A)) + A * (∫ t in a..b, ψ t) =
        ∫ t in a..b, ψ t * J (r * t) := by
    filter_upwards [hInt] with r hr
    rw [radial_subtraction_identity a b A r ψ J hψInt hr, sub_add_cancel]
  simpa only [zero_add] using (herror.add_const (A * ∫ t in a..b, ψ t)).congr' hidentity

end CriticalPoint
