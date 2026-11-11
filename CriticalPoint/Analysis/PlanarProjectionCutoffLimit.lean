module

public import CriticalPoint.Analysis.WeakLogEndSystem
import CriticalPoint.Analysis.SmoothBallCutoff
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! Removal of the scalar cutoff in the weak projection equations of §5.1. -/

public section
open Filter MeasureTheory Metric Set
open scoped Topology ContDiff
namespace CriticalPoint

private theorem exists_projection_cutoff_sequence :
    ∃ (f : ℕ → ℝ → ℝ) (K : ℝ), 0 ≤ K ∧
      (∀ j, ContDiff ℝ ∞ (f j) ∧ HasCompactSupport (f j) ∧
        (∀ t, ‖f j t‖ ≤ 1) ∧ ∀ t, ‖deriv (f j) t‖ ≤ K) ∧
      ∀ t, ∀ᶠ j in atTop, f j t = 1 ∧ deriv (f j) t = 0 := by
  obtain ⟨K,hK,h⟩ := exists_smooth_ball_cutoff (E := ℝ)
  choose f hs hc _ h₁ hb hd using fun j : ℕ ↦ h 0 ((j:ℝ)+1) ((j:ℝ)+2)
    (by positivity) (by linarith)
  refine ⟨f,K,hK.le,fun j ↦ ⟨hs j,hc j,fun t ↦ by
    simpa [Real.norm_of_nonneg (hb j t).1] using (hb j t).2,fun t ↦ ?_⟩,fun t ↦ ?_⟩
  · simpa only [norm_deriv_eq_norm_fderiv, show ((j:ℝ)+2)-((j:ℝ)+1)=1 by ring, div_one] using hd j t
  · obtain ⟨m,hm⟩ := exists_nat_gt ‖t‖
    filter_upwards [eventually_ge_atTop m] with j hj
    have hj' : ‖t‖ < (j:ℝ)+1 := by
      have := (Nat.cast_le.mpr hj : (m:ℝ) ≤ j)
      linarith
    have ht : t ∈ ball (0:ℝ) ((j:ℝ)+1) := by simpa using hj'
    have he : f j =ᶠ[𝓝 t] (fun _ ↦ (1:ℝ)) :=
      eventually_of_mem (isOpen_ball.mem_nhds ht) fun _ hx ↦ h₁ _ _ (ball_subset_closedBall hx)
    exact ⟨he.eq_of_nhds, he.deriv_eq.trans (deriv_const ..)⟩

private theorem weak_gradient_dominated_limit {D : TopologicalSpace.Opens ℂ}
    {f : ℕ → ℂ → ℝ} {a : ℂ → ℝ} {P : ℕ → ℂ → ℂ} {F : ℂ → ℂ}
    (hf : ∀ j, AEStronglyMeasurable (f j) (volume.restrict D))
    (hP : ∀ j, AEStronglyMeasurable (P j) (volume.restrict D))
    (hg : ∀ j, HasLogEndWeakGradient D (f j) (P j))
    {L H : ℂ → ℝ} (hL : IntegrableOn L D volume) (hH : IntegrableOn H D volume)
    (hfb : ∀ j, ∀ᵐ z ∂volume.restrict D, ‖f j z‖ ≤ L z)
    (hPb : ∀ j, ∀ᵐ z ∂volume.restrict D, ‖P j z‖ ≤ H z)
    (hl : ∀ z, ∀ᶠ j in atTop, f j z = a z ∧ P j z = F z) : HasLogEndWeakGradient D a F := by
  intro v φ
  let d (z : ℂ) := fderiv ℝ (φ : ℂ → ℝ) z v
  have hd : Continuous d := (φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨B,hB⟩ := (φ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) v).exists_bound_of_continuous hd
  obtain ⟨C,hC⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
  let μ := volume.restrict (D : Set ℂ)
  have hleft := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun j z ↦ f j z * d z) (f := fun z ↦ a z * d z) (fun z ↦ L z * B)
    (fun j ↦ (hf j).mul hd.aestronglyMeasurable) (hL.mul_const B) (fun j ↦ ?_) (.of_forall fun z ↦
      tendsto_const_nhds.congr' ((hl z).mono (fun j hj ↦ congrArg (· * d z) hj.1.symm)))
  · have hright := tendsto_integral_of_dominated_convergence (μ := μ)
      (F := fun j z ↦ inner ℝ (P j z) v * φ z) (f := fun z ↦ inner ℝ (F z) v * φ z)
      (fun z ↦ H z * ‖v‖ * C) (fun j ↦ (AEStronglyMeasurable.inner (hP j) aestronglyMeasurable_const).mul
      φ.continuous.aestronglyMeasurable) ((hH.mul_const _).mul_const _) (fun j ↦ ?_) (.of_forall fun z ↦
        tendsto_const_nhds.congr' ((hl z).mono fun j hj ↦ congrArg (fun p ↦ inner ℝ p v * φ z) hj.2.symm))
    · exact tendsto_nhds_unique hleft (hright.neg.congr fun j ↦ (hg j v φ).symm)
    · filter_upwards [hPb j] with z hz
      exact (norm_mul ..).le.trans (mul_le_mul ((norm_inner_le_norm ..).trans
        (mul_le_mul_of_nonneg_right hz (norm_nonneg _))) (hC z) (norm_nonneg _)
        (mul_nonneg ((norm_nonneg _).trans hz) (norm_nonneg _)))
  · filter_upwards [hfb j] with z hz
    exact (norm_mul ..).le.trans (mul_le_mul hz (hB z) (norm_nonneg _) ((norm_nonneg _).trans hz))

/-- Weak differentiation passes through squared scalar cutoffs whose derivatives
are uniformly bounded and eventually vanish at each fixed scalar value. -/
theorem weak_projection_gradient_of_cutoffs {D : TopologicalSpace.Opens ℂ}
    [IsFiniteMeasure (volume.restrict (D : Set ℂ))]
    {w a : ℂ → ℝ} {G F : ℂ → ℂ}
    (hw : AEStronglyMeasurable w (volume.restrict D))
    (ha : AEStronglyMeasurable a (volume.restrict D))
    (hG : IntegrableOn G D volume) (hF : IntegrableOn F D volume)
    (ha₁ : ∀ᵐ z ∂volume.restrict D, ‖a z‖ ≤ 1)
    (hgrad : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → (∀ t, ‖f t‖ ≤ 1) →
      HasLogEndWeakGradient D (fun z ↦ (f (w z))^2 * a z) (fun z ↦
        (2 * f (w z) * deriv f (w z) * a z) • G z + (f (w z))^2 • F z)) :
    HasLogEndWeakGradient D a F := by
  obtain ⟨f,K,hK,hf,hlim⟩ := exists_projection_cutoff_sequence
  have htm (j : ℕ) := (hf j).1.continuous.comp_aestronglyMeasurable hw
  have hdm (j : ℕ) := ((hf j).1.continuous_deriv (by simp)).comp_aestronglyMeasurable hw
  apply weak_gradient_dominated_limit
    (fun j ↦ ((htm j).pow 2).mul ha)
    (fun j ↦ ((((aestronglyMeasurable_const.mul (htm j)).mul (hdm j)).mul ha).smul
      hG.aestronglyMeasurable).add (((htm j).pow 2).smul hF.aestronglyMeasurable))
    (fun j ↦ hgrad (f j) (hf j).1 (hf j).2.1 (hf j).2.2.1)
    (L := fun _ ↦ (1:ℝ)) (H := fun z ↦ (2*K)*‖G z‖+‖F z‖)
    (integrable_const _) ((hG.norm.const_mul _).add hF.norm)
  · intro j
    filter_upwards [ha₁] with z hz
    change ‖f j (w z)^2 * a z‖ ≤ 1
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ((hf j).2.2.1 _))).trans hz
  · intro j
    filter_upwards [ha₁] with z hz
    change ‖(2 * f j (w z) * deriv (f j) (w z) * a z) • G z + (f j (w z))^2 • F z‖ ≤ _
    apply (norm_add_le ..).trans
    simp only [norm_smul, norm_mul, norm_pow, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    have h₁ := (hf j).2.2.1 (w z)
    have h₂ := (hf j).2.2.2 (w z)
    calc
      _ ≤ (2*1*K*1)*‖G z‖ + 1^2 * ‖F z‖ := by gcongr
      _ = _ := by ring
  · intro z
    filter_upwards [hlim (w z)] with j hj
    simp [hj.1,hj.2]

end CriticalPoint
