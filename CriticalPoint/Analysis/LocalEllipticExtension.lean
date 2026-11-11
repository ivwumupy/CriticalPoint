module

public import CriticalPoint.Analysis.PlanarAffineDirichlet
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Bounded extension of a local elliptic coefficient

A coefficient A continuous on an open planar neighborhood and coercive at p
can be frozen on a sufficiently small ball. The principal theorem constructs
an actual globally bounded measurable coefficient B, agreeing almost everywhere
with A on that ball, retaining half the ellipticity constant everywhere, and
arbitrarily close in L∞ to the constant coefficient A(p).

This supplies literal coefficient input to the affine Dirichlet existence
step of the local isothermal-coordinate construction in Section 5 of the
source paper. Continuity bounds the operator oscillation on a small ball;
its indicator extends the perturbation A−A(p) by zero. Native MemLp realizes
that bounded measurable perturbation in L∞. The Cauchy–Schwarz and operator
norm inequalities transfer the frozen ellipticity to the actual extension.
No elliptic existence or regularity result is assumed here.
-/

@[expose] public noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal Topology RealInnerProductSpace

namespace CriticalPoint

private theorem linfty_norm_le {B : Lp (ℂ →L[ℝ] ℂ) ∞ (volume : Measure ℂ)}
    {ε : ℝ} (hε : 0 ≤ ε) (hB : ∀ᵐ z ∂volume, ‖B z‖ ≤ ε) : ‖B‖ ≤ ε := by
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable B)]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (eLpNormEssSup_le_of_ae_bound hB)).trans_eq (ENNReal.toReal_ofReal hε)

private theorem coercive_of_operator_distance (A₀ B : ℂ →L[ℝ] ℂ) {c : ℝ}
    (hA : ∀ ξ : ℂ, c * ‖ξ‖ ^ 2 ≤ inner ℝ (A₀ ξ) ξ)
    (hB : ‖B - A₀‖ ≤ c / 2) (ξ : ℂ) :
    (c / 2) * ‖ξ‖ ^ 2 ≤ inner ℝ (B ξ) ξ := by
  have hinner := abs_real_inner_le_norm ((B - A₀) ξ) ξ
  have hop := (B - A₀).le_opNorm ξ
  have hmul : ‖(B - A₀) ξ‖ * ‖ξ‖ ≤ (c / 2) * ‖ξ‖ * ‖ξ‖ := by
    exact mul_le_mul_of_nonneg_right
      (hop.trans (mul_le_mul_of_nonneg_right hB (norm_nonneg ξ))) (norm_nonneg ξ)
  rw [sub_apply, inner_sub_left] at hinner
  nlinarith [hA ξ, (abs_le.mp (hinner.trans hmul)).1]

/-- Freezing a continuous locally elliptic coefficient yields an actual bounded
measurable elliptic field with arbitrarily small L∞ coefficient oscillation. -/
theorem exists_local_elliptic_coefficient_extension
    {U : Set ℂ} (hU : IsOpen U) {p : ℂ} (hp : p ∈ U)
    {A : ℂ → (ℂ →L[ℝ] ℂ)} (hA : ContinuousOn A U)
    {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ ξ : ℂ, c * ‖ξ‖ ^ 2 ≤ inner ℝ (A p ξ) ξ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ball p r ⊆ U ∧
      ∃ B : Lp (ℂ →L[ℝ] ℂ) ∞ (volume : Measure ℂ),
        (∀ᵐ z ∂volume.restrict (ball p r), B z = A z) ∧
        (∀ᵐ z ∂volume, ∀ ξ : ℂ, (c / 2) * ‖ξ‖ ^ 2 ≤ inner ℝ (B z ξ) ξ) ∧
        ‖B - planarConstantCoefficientLp (A p)‖ ≤ ε := by
  have hδ : 0 < min ε (c / 2) := lt_min hε (half_pos hc)
  have hnear : {z | ‖A z - A p‖ < min ε (c / 2)} ∈ 𝓝 p := by
    exact (hA p hp |>.continuousAt (hU.mem_nhds hp)).tendsto.eventually
      (Metric.ball_mem_nhds (A p) hδ) |>.mono (fun z hz ↦ by
        simpa only [Metric.mem_ball, dist_eq_norm] using hz)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hU.mem_nhds hp) hnear)
  have hrU : ball p r ⊆ U := fun z hz ↦ (hball hz).1
  have hosc : ∀ z ∈ ball p r, ‖A z - A p‖ ≤ min ε (c / 2) :=
    fun z hz ↦ (hball hz).2.le
  let D : ℂ → (ℂ →L[ℝ] ℂ) := (ball p r).indicator (fun z ↦ A z - A p)
  have hDmeas : AEStronglyMeasurable D (volume : Measure ℂ) := by
    apply (aestronglyMeasurable_indicator_iff isOpen_ball.measurableSet).mpr
    exact ((hA.mono hrU).sub continuousOn_const).aestronglyMeasurable isOpen_ball.measurableSet
  have hDbound : ∀ z, ‖D z‖ ≤ min ε (c / 2) := by
    intro z
    by_cases hz : z ∈ ball p r
    · simpa only [D, Set.indicator_of_mem hz] using hosc z hz
    · simp only [D, Set.indicator_of_notMem hz, norm_zero]
      exact hδ.le
  have hDlp : MemLp D ∞ (volume : Measure ℂ) :=
    memLp_top_of_bound hDmeas (min ε (c / 2)) (Filter.Eventually.of_forall hDbound)
  let B : Lp (ℂ →L[ℝ] ℂ) ∞ (volume : Measure ℂ) :=
    planarConstantCoefficientLp (A p) + hDlp.toLp D
  have hBae : B =ᵐ[volume] fun z ↦ A p + D z := by
    filter_upwards [Lp.coeFn_add (planarConstantCoefficientLp (A p)) (hDlp.toLp D),
      MemLp.coeFn_toLp (memLp_top_const (A p)), hDlp.coeFn_toLp] with z hadd hc₀ hd
    exact hadd.trans (congrArg₂ (· + ·) hc₀ hd)
  refine ⟨r, hr, hrU, B, ?_, ?_, ?_⟩
  · filter_upwards [ae_restrict_of_ae hBae, self_mem_ae_restrict isOpen_ball.measurableSet]
      with z hz hzin
    rw [hz]
    simp only [D, Set.indicator_of_mem hzin, add_sub_cancel]
  · filter_upwards [hBae] with z hz
    rw [hz]
    apply coercive_of_operator_distance (A p) (A p + D z) hcoer
    simpa only [add_sub_cancel_left] using (hDbound z).trans (min_le_right _ _)
  · have hsub : B - planarConstantCoefficientLp (A p) = hDlp.toLp D := by
      simp only [B, add_sub_cancel_left]
    rw [hsub]
    apply linfty_norm_le hε.le
    filter_upwards [hDlp.coeFn_toLp] with z hz
    rw [hz]
    exact (hDbound z).trans (min_le_left _ _)

end CriticalPoint
