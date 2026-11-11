module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Continuous derivative transfer through an injective bounded map

An injective bounded real-linear map `J : F →L[ℝ] G` between Banach spaces
reflects a continuous candidate Fréchet derivative on an open subset of a real
normed parameter space. The hypotheses concern the derivative of `J ∘ f` and
operator-norm continuity of the candidate `A`; no regularity of `f` or bound
for an inverse of `J` is assumed.

On each sufficiently short segment, Banach-valued fundamental calculus computes
the increment of `J ∘ f`. Commuting `J` with the continuous `F`-valued integral
and using injectivity recovers the increment of `f`. Subtracting the candidate
linear term expresses the remainder as an integral of `(A (t + u • h) - A t) h`.
Continuity of `A` and the operator-norm estimate bound this by `ε * ‖h‖`, which
is the Fréchet differentiability criterion.

This supplies the Banach calculus used to pass from native original-volume L2
parameter derivatives to continuous-function derivatives in the eigenfunction
regularity argument supporting Uhlenbeck (1976), pp. 1063–1064, 1075–1076,
and Gu–Yau, `critical-points.pdf`, p. 2. The geometric application retains its
original manifold, smooth metric, operators, volume and metric topology.
-/

public section

open Set Filter MeasureTheory
open scoped Topology

namespace CriticalPoint

variable {P F G : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

private theorem sub_eq_integral_segment
    (J : F →L[ℝ] G) (hJ : Function.Injective J)
    (Ω : Set P) (f : P → F) (A : P → P →L[ℝ] F)
    (hA : ContinuousOn A Ω)
    (hd : ∀ t ∈ Ω, HasFDerivAt (fun s ↦ J (f s)) (J.comp (A t)) t)
    (x h : P) (hseg : ∀ u ∈ uIcc (0 : ℝ) 1, x + u • h ∈ Ω) :
    f (x + h) - f x = ∫ u in (0 : ℝ)..1, A (x + u • h) h := by
  have hc : ContinuousOn (fun u : ℝ ↦ A (x + u • h) h) (uIcc 0 1) :=
    (hA.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
      hseg).clm_apply continuousOn_const
  apply hJ
  rw [map_sub, ← J.intervalIntegral_comp_comm hc.intervalIntegrable]
  symm
  have hline (u : ℝ) : HasDerivAt (fun v : ℝ ↦ x + v • h) h u := by
    simpa using ((hasDerivAt_id u).smul_const h).const_add x
  simpa only [ContinuousLinearMap.comp_apply, Function.comp_apply,
    one_smul, zero_smul, add_zero] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu ↦ (hd _ (hseg u hu)).comp_hasDerivAt u (hline u))
      (J.continuous.comp_continuousOn hc).intervalIntegrable

/-- Lift a continuous candidate derivative through an injective bounded linear map
between real Banach spaces, without assuming continuity of the original function
or a bounded inverse for the map. -/
theorem hasFDerivAt_of_injective_comp
    (J : F →L[ℝ] G) (hJ : Function.Injective J)
    (Ω : Set P) (f : P → F) (A : P → P →L[ℝ] F)
    (hΩ : IsOpen Ω) (hA : ContinuousOn A Ω)
    (hd : ∀ t ∈ Ω, HasFDerivAt (fun s ↦ J (f s)) (J.comp (A t)) t)
    (t : P) (ht : t ∈ Ω) : HasFDerivAt f (A t) t := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hn : Ω ∩ A ⁻¹' Metric.ball (A t) ε ∈ 𝓝 t :=
    inter_mem (hΩ.mem_nhds ht)
      (((hA t ht).continuousAt (hΩ.mem_nhds ht)).preimage_mem_nhds
        (Metric.ball_mem_nhds (A t) hε))
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp hn
  filter_upwards [Metric.ball_mem_nhds (0 : P) hδ] with h hh
  have hh' : ‖h‖ < δ := by simpa using hh
  have hball (u : ℝ) (hu : u ∈ uIcc (0 : ℝ) 1) : t + u • h ∈ Metric.ball t δ := by
    have hu' : 0 ≤ u ∧ u ≤ 1 := by simpa using hu
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hu'.1]
    exact (mul_le_of_le_one_left (norm_nonneg h) hu'.2).trans_lt hh'
  have hseg (u : ℝ) (hu : u ∈ uIcc (0 : ℝ) 1) : t + u • h ∈ Ω :=
    (hδsub (hball u hu)).1
  have hc : ContinuousOn (fun u : ℝ ↦ A (t + u • h) h) (uIcc 0 1) :=
    (hA.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
      hseg).clm_apply continuousOn_const
  rw [sub_eq_integral_segment J hJ Ω f A hA hd t h hseg]
  have heq : (∫ u in (0 : ℝ)..1, A (t + u • h) h) - A t h =
      ∫ u in (0 : ℝ)..1, (A (t + u • h) - A t) h := by
    simp only [sub_apply]
    rw [intervalIntegral.integral_sub hc.intervalIntegrable intervalIntegrable_const]
    simp
  rw [heq]
  have hbound (u : ℝ) (hu : u ∈ uIoc (0 : ℝ) 1) :
      ‖(A (t + u • h) - A t) h‖ ≤ ε * ‖h‖ := by
    have hu' : u ∈ uIcc (0 : ℝ) 1 := uIoc_subset_uIcc hu
    have hclose : ‖A (t + u • h) - A t‖ < ε := by
      simpa only [mem_preimage, Metric.mem_ball, dist_eq_norm] using
        (hδsub (hball u hu')).2
    exact ((A (t + u • h) - A t).le_opNorm h).trans
      (mul_le_mul_of_nonneg_right hclose.le (norm_nonneg h))
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbound

end CriticalPoint
