module

public import CriticalPoint.Analysis.WeakLogEndSystem
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Tactic

/-! Localization of the first-order projection equations to a finite energy strip. -/

public section
open Filter MeasureTheory Metric Set
open scoped ContDiff Topology
namespace CriticalPoint

/-- The strict-sublevel Dirichlet budget puts the two weighted sources in L²
and the cutoff gradient in L¹. -/
theorem planar_cutoff_sources_memLp {D : TopologicalSpace.Opens ℂ}
    [IsFiniteMeasure (volume.restrict (D : Set ℂ))] {w : ℂ → ℝ} {G : ℂ → ℂ}
    (hw : AEStronglyMeasurable w (volume.restrict (D : Set ℂ)))
    (hG : AEStronglyMeasurable G (volume.restrict (D : Set ℂ)))
    (hsub : ∀ m : ℕ, 0 < m → IntegrableOn (fun z ↦ ‖G z‖ ^ 2)
      ((D : Set ℂ) ∩ {z | |w z| < (m : ℝ)}) volume)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    IntegrableOn (fun z ↦ deriv f (w z) • G z) D volume ∧
    MemLp (fun z ↦ (deriv f (w z)-2*f (w z))*(G z).re) 2 (volume.restrict (D : Set ℂ)) ∧
    MemLp (fun z ↦ (deriv f (w z)-2*f (w z))*(G z).im) 2 (volume.restrict (D : Set ℂ)) := by
  let μ := volume.restrict (D : Set ℂ)
  obtain ⟨R,hR,hs⟩ := hc.isBounded.subset_ball_lt 0 (0:ℝ)
  obtain ⟨m,hm⟩ := exists_nat_gt R
  have hm' : 0 < m := by exact_mod_cast hR.trans hm
  let S := {z : ℂ | |w z| < (m : ℝ)}
  have hS : NullMeasurableSet S μ := hw.norm.nullMeasurableSet_lt aestronglyMeasurable_const
  have hi : IntegrableOn (fun z ↦ ‖G z‖ ^ 2) S μ := by
    simpa only [S, μ, IntegrableOn, Measure.restrict_restrict' D.isOpen.measurableSet, inter_comm]
      using hsub m hm'
  have htr : MemLp (S.indicator G) 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm (hG.indicator₀ hS)).mpr
    apply (hi.integrable_indicator₀ hS).congr
    filter_upwards with z
    by_cases hz : z ∈ S <;> simp [hz]
  have hcoeff {q : ℝ → ℝ} (hq : Continuous q) (hcq : HasCompactSupport q)
      (ho : ∀ z, z ∉ S → q (w z) = 0) : MemLp (fun z ↦ q (w z) • G z) 2 μ := by
    obtain ⟨B,hB⟩ := hcq.exists_bound_of_continuous hq
    have hb : MemLp (fun z ↦ q (w z)) ⊤ μ := memLp_top_of_bound
      (hq.comp_aestronglyMeasurable hw) B (.of_forall fun z ↦ hB (w z))
    apply (hb.smul (r := 2) htr).ae_eq
    filter_upwards with z
    by_cases h : z ∈ S <;> simp [h, ho]
  have hout (z : ℂ) (hz : z ∉ S) : w z ∉ tsupport f := by
    intro h
    apply hz
    have h' := hs h
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs] at h'
    exact h'.trans hm
  have hd := hcoeff (hf.continuous_deriv (by simp)) hc.deriv
    (fun z hz ↦ deriv_of_notMem_tsupport (hout z hz))
  have hf' := hcoeff hf.continuous hc (fun z hz ↦ image_eq_zero_of_notMem_tsupport (hout z hz))
  have hQ : MemLp (fun z ↦ (deriv f (w z) - 2*f (w z)) • G z) 2 μ := by
    apply (hd.sub (hf'.const_smul (2:ℝ))).ae_eq
    filter_upwards with z
    change deriv f (w z) • G z - (2 : ℝ) • (f (w z) • G z) = _
    rw [smul_smul, sub_smul]
  exact ⟨hd.integrable (by norm_num),
    (by simpa only [Complex.reCLM_apply, Complex.smul_re, smul_eq_mul] using
      hQ.continuousLinearMap_comp Complex.reCLM),
    (by simpa only [Complex.imCLM_apply, Complex.smul_im, smul_eq_mul] using
      hQ.continuousLinearMap_comp Complex.imCLM)⟩

end CriticalPoint
