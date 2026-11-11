module

public import CriticalPoint.Analysis.HelmholtzHeadGrowth
public import CriticalPoint.Analysis.EnergyDecayBootstrap
import Mathlib.Tactic

/-! The energy bootstrap and high angular frequencies, Propositions 7.3 and 7.10. -/

public section
open MeasureTheory Set Real
open scoped ContDiff
namespace CriticalPoint

/-- Apply (7.1) to a disk using Proposition 7.2. -/
theorem energy_disk_dirichlet_of_growth {E : ℂ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hsub : ∀ b > 0, IntegrableOn (fun z ↦ ‖fderiv ℝ E z‖^2) {z | E z ≤ b} ∧
      (∫ z in {z | E z ≤ b}, ‖fderiv ℝ E z‖^2) ≤ K*(b^2/2))
    (hg : ∀ δ : ℝ, 0 < δ → ∃ B > (0 : ℝ), ∀ z, E z ≤ B*(1+‖z‖)^δ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R →
      (∫ z in Metric.ball (0 : ℂ) R, ‖fderiv ℝ E z‖^2) ≤ C * R^δ := by
  obtain ⟨B, hB, hb⟩ := hg (δ/2) (by linarith)
  refine ⟨K*B^2/2 * (2:ℝ)^δ, by positivity, fun R hR ↦ ?_⟩
  let b := B*(2*R)^(δ/2)
  have hpos : 0 < 2*R := by linarith
  obtain ⟨hi, hI⟩ := hsub b (mul_pos hB (rpow_pos_of_pos hpos _))
  have hset : Metric.ball (0:ℂ) R ⊆ {z | E z ≤ b} := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    exact (hb z).trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (by positivity) (by linarith : 1+‖z‖ ≤ 2*R) (by linarith)) hB.le)
  apply (setIntegral_mono_set hi (.of_forall fun _ ↦ sq_nonneg _) (.of_forall hset)).trans
  apply hI.trans_eq
  dsimp only [b]
  rw [mul_pow, ← rpow_two ((2*R)^_), ← rpow_mul hpos.le, show δ/2*2=δ by ring,
    mul_rpow (by norm_num) (by linarith : 0 ≤ R)]
  ring

/-- The coefficient tail of Proposition 7.10 from (7.1), (7.3), (7.5) and the
pointwise decay of Proposition 7.8. All estimates apply to the radial transform
of the same smooth energy function. -/
theorem helmholtz_coefficient_tail (c : ℤ → ℂ) (E : ℂ → ℝ) (hE : ContDiff ℝ ∞ E)
    {n : ℕ} (j : Fin n → ℤ) (η : Fin n → ℂ)
    (hrec : ∀ m, c m = ∑ i, η i * angularProductColumn c (j i) m)
    (hrep : ∀ i m, angularProductColumn c (j i) m =
      2 * ∫ r, polarEnergyMode E (m+j i-4) r * angularRecoveryKernel m (j i) r ∂hankelMeasure)
    {K C ε : ℝ} (hK : 0 ≤ K) (hC : 0 < C) (hε₀ : 0 ≤ ε) (hε : ε ≤ 1)
    (hdec : ∀ z, E z ≤ C*(1+‖z‖)^(-1+ε))
    (hsub : ∀ b > 0, IntegrableOn (fun z ↦ ‖fderiv ℝ E z‖^2) {z | E z ≤ b} ∧
      (∫ z in {z | E z ≤ b}, ‖fderiv ℝ E z‖^2) ≤ K*(b^2/2)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ M : ℝ, 1 ≤ M → ∀ T : Finset ℤ,
      (∀ m ∈ T, M < |(m:ℝ)|) → ∑ m ∈ T, ‖c m‖^2 ≤ A*M^(-2+2*ε) := by
  let G := fun z ↦ ‖fderiv ℝ E z‖^2
  let B := K*(C^2/2)
  let A := (2*π)⁻¹ * B
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hfull : {z | E z ≤ C} = univ := eq_univ_of_forall fun z ↦
    (hdec z).trans (mul_le_of_le_one_right hC.le (rpow_le_one_of_one_le_of_nonpos
      (by linarith [norm_nonneg z]) (by linarith)))
  obtain ⟨hGi, hG⟩ := hsub C hC
  rw [hfull, integrableOn_univ] at hGi
  rw [hfull, setIntegral_univ] at hG
  change Integrable G at hGi
  change (∫ z, G z) ≤ B at hG
  have hnon : ∀ z, 0 ≤ G z := fun _ ↦ sq_nonneg _
  have hpi : 0 ≤ (2*π)⁻¹ := by positivity
  apply coefficient_sq_tail_of_hankel_bounds c j η hrec (fun i m ↦ polarEnergyMode E (m+j i-4))
    (fun i m ↦ angularRecoveryKernel m (j i)) hrep _ (fun i m ↦ memLp_angularRecoveryKernel ..)
    ε hε (fun i ↦ angularRecoveryKernel_tail_bounds (j i))
  · intro i
    refine ⟨A, A, hA, hA, fun R hR T ↦ ⟨?_, ?_⟩⟩
    · have h := integral_shifted_polarEnergyMode_le hE (measurableSet_Ioc (a := 0) (b := R))
        hGi.integrableOn T (j i)
      apply h.trans
      exact (mul_le_mul_of_nonneg_left ((setIntegral_le_integral hGi (.of_forall hnon)).trans hG)
        hpi).trans (le_mul_of_one_le_right hA (one_le_rpow hR (by positivity)))
    · have h := integral_shifted_polarEnergyMode_le hE (measurableSet_Ioc (a := 0) (b := R)).compl
        hGi.integrableOn T (j i)
      have heq : (norm : ℂ → ℝ) ⁻¹' (Ioc 0 R)ᶜ =ᵐ[volume] {z | R < ‖z‖} := by
        filter_upwards [volume.ae_ne (0:ℂ)] with z hz
        simp [norm_pos_iff.mpr hz]
      obtain ⟨_, htail⟩ := exterior_energy_gradient_decay hC hε hdec hsub
        (zero_lt_one.trans_le hR)
      rw [setIntegral_congr_set heq] at h
      apply h.trans ((mul_le_mul_of_nonneg_left htail hpi).trans_eq ?_)
      dsimp [A,B]
      ring
  · intro i m
    simpa only [Measure.restrict_univ] using memLp_polarEnergyMode_restrict hE
      MeasurableSet.univ (s := (univ : Set ℝ)) (by simpa using hGi) (m+j i-4)

end CriticalPoint
