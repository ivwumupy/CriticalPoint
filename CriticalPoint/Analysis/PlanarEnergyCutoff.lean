module

public import CriticalPoint.Analysis.SmoothBallCutoff
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! Compact tests away from the zero set of a nonnegative smooth energy. -/

public section
open Filter Set Metric MeasureTheory
open scoped ContDiff Topology
namespace CriticalPoint

/-- Cutoffs in logarithmic energy allow distributional tests to cross its zero set.
Their differentials are dominated by a fixed multiple of the logarithmic differential. -/
theorem exists_log_energy_cutoffs {E : ℂ → ℝ} (hE : ContDiff ℝ ∞ E)
    (hE₀ : ∀ x, 0 ≤ E x) :
    ∃ K > (0 : ℝ), ∃ χ : ℕ → ℂ → ℝ,
      (∀ n, ContDiff ℝ ∞ (χ n) ∧ tsupport (χ n) ⊆ {x | 0 < E x} ∧
        (∀ x, 0 ≤ χ n x ∧ χ n x ≤ 1) ∧
        ∀ x, ‖fderiv ℝ (χ n) x‖ ≤ K * ‖fderiv ℝ (fun y ↦ Real.log (E y)) x‖) ∧
      ∀ x, 0 < E x → ∀ᶠ n in atTop, χ n =ᶠ[𝓝 x] fun _ ↦ 1 := by
  classical
  obtain ⟨K,hK,hs⟩ := exists_smooth_ball_cutoff (E := ℝ)
  let a (n : ℕ) := (n : ℝ) + 1
  have ha (n : ℕ) : 1 ≤ a n := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hap (n : ℕ) : 0 < a n := zero_lt_one.trans_le (ha n)
  choose c hc _hcomp ht hone hb hd using
    fun n : ℕ ↦ hs 0 (a n) (2 * a n) (hap n) (by linarith [hap n])
  let V := fun x ↦ Real.log (E x)
  let χ (n : ℕ) (x : ℂ) := if E x = 0 then 0 else c n (V x)
  have hoff (n : ℕ) {x : ℂ} (hx : E x = 0) : χ n =ᶠ[𝓝 x] 0 := by
    have hg : E x < Real.exp (-(2 * a n)) := hx ▸ Real.exp_pos _
    filter_upwards [hE.continuous.continuousAt.eventually_lt_const hg] with y hy
    by_cases hz : E y = 0
    · simp [χ,hz]
    have hlog := (Real.log_lt_iff_lt_exp (lt_of_le_of_ne (hE₀ y) (Ne.symm hz))).mpr hy
    have hout : V y ∉ closedBall (0 : ℝ) (2 * a n) := by
      simp only [mem_closedBall, Real.dist_eq, sub_zero, not_le, V]
      exact lt_of_lt_of_le (by linarith : 2 * a n < -Real.log (E y)) (neg_le_abs _)
    simp [χ, hz, image_eq_zero_of_notMem_tsupport (fun h ↦ hout (ht n h))]
  have hon (n : ℕ) {x : ℂ} (hx : E x ≠ 0) : χ n =ᶠ[𝓝 x] c n ∘ V := by
    filter_upwards [hE.continuous.continuousAt.eventually_ne hx] with y hy
    simp [χ,hy]
  refine ⟨K,hK,χ,fun n ↦ ⟨?_,?_,?_,?_⟩,?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases h : E x = 0
    · exact contDiffAt_const.congr_of_eventuallyEq (hoff n h)
    · exact ((hc n).contDiffAt.comp x (hE.contDiffAt.log h)).congr_of_eventuallyEq (hon n h)
  · intro x hx
    by_contra! h
    exact (notMem_tsupport_iff_eventuallyEq.mpr (hoff n (le_antisymm (le_of_not_gt h) (hE₀ x)))) hx
  · intro x
    by_cases h : E x = 0
    · simp [χ,h]
    · simpa [χ,h] using hb n (V x)
  · intro x
    by_cases h : E x = 0
    · rw [(hoff n h).fderiv_eq, fderiv_zero, Pi.zero_apply, norm_zero]
      positivity
    · have hV : DifferentiableAt ℝ V x := (hE.differentiable (by simp) x).log h
      rw [(hon n h).fderiv_eq, fderiv_comp x ((hc n).differentiable (by simp) _) hV]
      apply (ContinuousLinearMap.opNorm_comp_le ..).trans
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      calc
        ‖fderiv ℝ (c n) (V x)‖ ≤ K / (2 * a n - a n) := hd n _
        _ ≤ K := (div_le_iff₀ (by linarith [hap n])).mpr (by nlinarith [mul_le_mul_of_nonneg_left (ha n) hK.le])
  · intro x hx
    obtain ⟨N,hN⟩ := exists_nat_gt |V x|
    filter_upwards [eventually_ge_atTop N] with n hn
    have hlt : |V x| < a n := hN.trans_le ((Nat.cast_le.mpr hn).trans (by dsimp [a]; linarith))
    have hV : ContinuousAt V x := hE.continuous.continuousAt.log hx.ne'
    filter_upwards [hon n hx.ne', hV.abs.eventually_lt_const hlt] with y hy hy'
    rw [hy]
    exact hone n (V y) (by simpa [Real.dist_eq] using hy'.le)

/-- A bounded tensor row has the same distributional divergence across the zero
set of the energy when both fields vanish there and the logarithmic differential
is locally integrable against the test. -/
theorem planar_divergence_across_energy_zeros {E : ℂ → ℝ} (hE : ContDiff ℝ ∞ E)
    (hE₀ : ∀ x, 0 ≤ E x) (A : Fin 2 → ℂ → ℝ) (D : ℂ → ℝ) (e : Fin 2 → ℂ)
    (hA : ∀ j, Measurable (A j)) {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ j x, |A j x| ≤ B)
    (hz : ∀ x, E x = 0 → D x = 0 ∧ ∀ j, A j x = 0)
    (hweak : ∀ τ : ℂ → ℝ, ContDiff ℝ ∞ τ → HasCompactSupport τ →
      tsupport τ ⊆ {x | 0 < E x} →
      (∑ j, ∫ x, A j x * fderiv ℝ τ x (e j)) = -(∫ x, τ x * D x))
    {ψ : ℂ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hD : Integrable (fun x ↦ ψ x * D x) volume)
    (hL : Integrable (fun x ↦ |ψ x| * ‖fderiv ℝ (fun y ↦ Real.log (E y)) x‖) volume) :
    (∑ j, ∫ x, A j x * fderiv ℝ ψ x (e j)) = -(∫ x, ψ x * D x) := by
  obtain ⟨K,hK,χ,hχ,hone⟩ := exists_log_energy_cutoffs hE hE₀
  let τ (n : ℕ) := χ n * ψ
  have ht (n : ℕ) : ContDiff ℝ ∞ (τ n) := (hχ n).1.mul hψ
  have hτ (n : ℕ) := hweak (τ n) (ht n) hc.mul_left (tsupport_mul_subset_left.trans (hχ n).2.1)
  have heq (x : ℂ) (hx : 0 < E x) : ∀ᶠ n in atTop, τ n =ᶠ[𝓝 x] ψ := by
    filter_upwards [hone x hx] with n hn
    filter_upwards [hn] with y hy
    simp [τ, hy]
  have hχb (n : ℕ) (x : ℂ) : ‖χ n x‖ ≤ 1 := by
    obtain ⟨h₀,h₁⟩ := (hχ n).2.2.1 x
    rwa [Real.norm_of_nonneg h₀]
  have hτlim (j : Fin 2) : Tendsto (fun n ↦ ∫ x, A j x * fderiv ℝ (τ n) x (e j))
      atTop (𝓝 (∫ x, A j x * fderiv ℝ ψ x (e j))) := by
    let V := fun x ↦ Real.log (E x)
    let L := fun x ↦ |ψ x| * ‖fderiv ℝ V x‖
    let b := fun x ↦ B * (‖fderiv ℝ ψ x (e j)‖ + L x * (K * ‖e j‖))
    apply tendsto_integral_of_dominated_convergence b
    · intro n
      exact ((hA j).mul (((ht n).continuous_fderiv (by simp)).clm_apply continuous_const).measurable).aestronglyMeasurable
    · have hI : Integrable (fun x ↦ ‖fderiv ℝ ψ x (e j)‖) volume :=
          (((hψ.continuous_fderiv (by simp)).clm_apply (continuous_const (y := e j))).integrable_of_hasCompactSupport
            (hc.fderiv_apply ℝ _)).norm
      exact (hI.add (hL.mul_const _)).const_mul _
    · intro n
      filter_upwards with x
      have h := (hχ n).2.2.2 x
      have hχd : ‖fderiv ℝ (χ n) x (e j)‖ ≤ K * ‖fderiv ℝ V x‖ * ‖e j‖ :=
        ((fderiv ℝ (χ n) x).le_opNorm _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
      change ‖A j x * fderiv ℝ (fun y ↦ χ n y * ψ y) x (e j)‖ ≤ _
      rw [norm_mul, fderiv_fun_mul ((hχ n).1.differentiable (by simp) x) (hψ.differentiable (by simp) x)]
      simp only [add_apply, smul_apply, smul_eq_mul]
      refine (mul_le_mul (hbound j x) ?_ (norm_nonneg _) hB)
      refine (norm_add_le ..).trans ?_
      rw [norm_mul, norm_mul]
      have h₁ := mul_le_mul_of_nonneg_right (hχb n x) (norm_nonneg (fderiv ℝ ψ x (e j)))
      have h₂ := mul_le_mul_of_nonneg_left hχd (norm_nonneg (ψ x))
      change _ ≤ _ + (|ψ x| * ‖fderiv ℝ V x‖) * _
      simpa only [one_mul, Real.norm_eq_abs, mul_assoc, mul_left_comm, mul_comm] using add_le_add h₁ h₂
    · filter_upwards with x
      by_cases h : E x = 0
      · simp [(hz x h).2 j]
      · apply tendsto_const_nhds.congr'
        filter_upwards [heq x (lt_of_le_of_ne (hE₀ x) (Ne.symm h))] with n hn
        rw [hn.fderiv_eq]
  have hDlim : Tendsto (fun n ↦ ∫ x, τ n x * D x) atTop (𝓝 (∫ x, ψ x * D x)) := by
    apply tendsto_integral_of_dominated_convergence (fun x ↦ ‖ψ x * D x‖)
    · intro n
      change AEStronglyMeasurable (fun x ↦ (χ n x * ψ x) * D x) _
      simp_rw [mul_assoc]
      exact (hχ n).1.continuous.aestronglyMeasurable.mul hD.aestronglyMeasurable
    · exact hD.norm
    · intro n
      filter_upwards with x
      change ‖(χ n x * ψ x) * D x‖ ≤ _
      rw [mul_assoc, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχb n x)
    · filter_upwards with x
      by_cases h : E x = 0
      · simp [(hz x h).1]
      · apply tendsto_const_nhds.congr'
        filter_upwards [heq x (lt_of_le_of_ne (hE₀ x) (Ne.symm h))] with n hn
        rw [hn.self_of_nhds]
  exact tendsto_nhds_unique ((tendsto_finsetSum Finset.univ fun j _ ↦ hτlim j).congr hτ) hDlim.neg

end CriticalPoint
