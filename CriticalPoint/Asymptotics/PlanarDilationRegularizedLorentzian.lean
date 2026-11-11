module

public import CriticalPoint.Asymptotics.PlanarDilationTruncatedEnergy
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic

/-! Scale invariance of the regularized Lorentzian Dirichlet bound in (6.5). -/

public section
open Filter MeasureTheory Set Real
open scoped Topology ContDiff Manifold
namespace CriticalPoint.SphereWavelengthSequence

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
    [CompactSpace M] [T2Space M] {g : SmoothMetric M} (s : SphereWavelengthSequence g)

/-- The weighted logarithmic gradient of a regularized planar dilation dominates
the scalar gradient and satisfies the same bound at every scale and every center. -/
theorem planar_dilation_regularized_weighted {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {U : Plane → ℝ} (hU : ContDiff ℝ ∞ U)
    (hu : ∀ x, Tendsto (fun j ↦ s.rescaled (φ j) x) atTop (𝓝 (U x)))
    (hd : ∀ x, Tendsto (fun j ↦ fderiv ℝ (s.rescaled (φ j)) x) atTop (𝓝 (fderiv ℝ U x)))
    (hdd : ∀ x, Tendsto (fun j ↦ fderiv ℝ (fderiv ℝ (s.rescaled (φ j))) x) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ U) x))) :
    let E := fun x ↦ U x ^ 2 + ‖fderiv ℝ U x‖ ^ 2
    ∃ K : ℝ, 0 < K ∧ ∀ R > (0 : ℝ), ∀ ε > 0,
      let v := fun x : Plane ↦ log (E (R • x) + ε)
      let A := fun x : Plane ↦ R * ‖fderiv ℝ E (R • x)‖ /
        (‖fderiv ℝ U (R • x)‖ * √(E (R • x) + ε))
      ContDiff ℝ ∞ v ∧ Measurable A ∧ (∀ x, ‖fderiv ℝ v x‖ ≤ A x) ∧
        ∀ H > 0, ∀ m : ℝ,
          Integrable (fun x ↦ A x ^ 2 / (H ^ 2 + (v x - m) ^ 2)) ∧
          (∫ x, A x ^ 2 / (H ^ 2 + (v x - m) ^ 2)) ≤ K * π / H := by
  intro E
  obtain ⟨K, hK, hL⟩ := s.planar_limit_regularized_lorentzian_bound hφ
    (hU.of_le (by simp)) hu hd hdd
  refine ⟨K, hK, ?_⟩
  intro R hR ε hε v A
  obtain ⟨hE, hcrit⟩ := planar_energy_calculus hU
  change ContDiff ℝ ∞ E at hE
  change ∀ x, fderiv ℝ U x = 0 → fderiv ℝ E x = 0 at hcrit
  have hp (x : Plane) : 0 < E x + ε := by dsimp [E]; positivity
  let f := fun y : Plane ↦ log (E y + ε)
  have hf : ContDiff ℝ ∞ f := (hE.add contDiff_const).log fun x ↦ (hp x).ne'
  have hf' (x : Plane) : fderiv ℝ f x = (E x + ε)⁻¹ • fderiv ℝ E x := by
    change fderiv ℝ (fun y ↦ log (E y + ε)) x = _
    rw [fderiv.log ((hE.differentiable (by simp) x).add_const _) (hp x).ne', fderiv_add_const]
  refine ⟨hf.comp (contDiff_id.const_smul R), ?_, ?_, ?_⟩
  · have hs : Continuous (fun x : Plane ↦ R • x) := continuous_const_smul R
    exact (continuous_const.mul ((hE.continuous_fderiv (by simp)).norm.comp hs)).measurable.div
      ((((hU.continuous_fderiv (by simp)).norm.comp hs).mul
        ((hE.continuous.comp hs).add continuous_const).sqrt).measurable)
  · intro x
    change ‖fderiv ℝ (fun y : Plane ↦ f (R • y)) x‖ ≤ _
    rw [fderiv_comp_smul, hf', norm_smul, norm_smul, Real.norm_of_nonneg hR.le,
      Real.norm_of_nonneg (inv_nonneg.mpr (hp _).le)]
    by_cases hz : fderiv ℝ U (R • x) = 0
    · simp [A, hz, hcrit _ hz]
    have hG := norm_pos_iff.mpr hz
    have hle : ‖fderiv ℝ U (R • x)‖ ≤ √(E (R • x) + ε) := by
      apply Real.le_sqrt_of_sq_le
      dsimp [E]
      linarith [sq_nonneg (U (R • x))]
    have hden : 0 < ‖fderiv ℝ U (R • x)‖ * √(E (R • x) + ε) :=
      mul_pos hG (Real.sqrt_pos.mpr (hp _))
    apply le_trans (b := R * ‖fderiv ℝ E (R • x)‖ / (E (R • x) + ε))
    · apply le_of_eq
      rw [div_eq_mul_inv]
      ring
    · apply div_le_div_of_nonneg_left (mul_nonneg hR.le (norm_nonneg _)) hden
      exact (mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (hp _).le)
  · intro H hH m
    let W := fun x ↦ ‖fderiv ℝ E x‖ ^ 2 / (‖fderiv ℝ U x‖ ^ 2 *
      (E x + ε) * (H ^ 2 + (log (E x + ε) - m) ^ 2))
    obtain ⟨hi, hI⟩ := hL ε hε.le m H hH
    change Integrable W at hi
    have heq : (fun x ↦ A x ^ 2 / (H ^ 2 + (v x - m) ^ 2)) =
        fun x ↦ R ^ 2 * W (R • x) := by
      funext x
      simp only [A, W, v, div_pow, mul_pow, Real.sq_sqrt (hp _).le, div_div, mul_div_assoc]
    rw [heq]
    refine ⟨((integrable_comp_smul_iff volume W hR.ne').mpr hi).const_mul _, ?_⟩
    have he := Measure.setIntegral_comp_smul_of_pos volume W univ hR
    simp only [Measure.restrict_univ, Set.smul_set_univ₀ hR.ne', smul_eq_mul,
      show Module.finrank ℝ Plane = 2 by simp [Plane]] at he
    rw [integral_const_mul, he, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hR.ne'), one_mul]
    exact hI

end CriticalPoint.SphereWavelengthSequence
