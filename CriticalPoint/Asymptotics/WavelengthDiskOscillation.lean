module

public import CriticalPoint.Asymptotics.WavelengthDirichletWeight
public import CriticalPoint.Analysis.LocalLogEnergyOscillation
public import CriticalPoint.Asymptotics.WavelengthEnergyUpperBound
import CriticalPoint.Analysis.SquareSobolevPoincare
import CriticalPoint.Analysis.ChartL1Poincare
import Mathlib.Tactic

/-! Centered oscillation of logarithmic energies in the wavelength disks of §6.1. -/

public section
open Bundle Filter Set MeasureTheory Metric
open scoped Manifold ContDiff Topology

namespace CriticalPoint.SphereWavelengthSequence

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold model ∞ M]
    [CompactSpace M] [T2Space M] {g : SmoothMetric M} (s : SphereWavelengthSequence g)

private theorem disk_oscillation_of_enclosing_sobolev {r : ℝ} (hr : 0 < r)
    {K : Set Plane} (hK : IsCompact K) (hsub : ball (0 : Plane) r ⊆ K)
    {S : ℝ} (hS : 0 < S)
    (hsob : ∀ (f : Plane → ℝ) (U : Set Plane), IsOpen U → K ⊆ U → ContDiffOn ℝ ∞ f U →
      √(∫ x in K, (f x - ⨍ y in K, f y) ^ 2) ≤ S * ∫ x in K, ‖fderiv ℝ f x‖) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ B : ℝ, ∀ᶠ j in atTop, ∀ ε > 0,
      let v := regularizedLogEnergy (s.u j) (s.lam j) ε ∘ s.chart j
      (∫ x in ball (0 : Plane) r, |v x - ⨍ y in ball (0 : Plane) r, v y|) ≤ B := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨C, hC, hw⟩ := s.exists_uniform_disk_lorentzian_bound
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball 0
  let B := (4 * Real.pi * C * S ^ 2 * (volume.real K) ^ (1 / 2 : ℝ)) ^ 2
  refine ⟨2 * (volume.real K + B), ?_⟩
  filter_upwards [hw R, s.domains R, s.eigenvalue_limit.eventually_gt_atTop 0]
    with j hwj hdom hlam
  intro ε hε
  let f := regularizedLogEnergy (s.u j) (s.lam j) ε ∘ s.chart j
  let U := (s.chart j).source
  have hKU : K ⊆ U := hR.trans (ball_subset_closedBall.trans hdom)
  have hf : ContDiffOn ℝ ∞ f U :=
    ((regularizedLogEnergy_contMDiff _ (s.eigen j).1 _ _ hlam.le hε).comp_contMDiffOn
      (s.chart j).contMDiffOn).contDiffOn
  have hDf : ContinuousOn (fderiv ℝ f) U := fun x hx ↦
    (((hf x hx).contDiffAt ((s.chart j).open_source.mem_nhds hx)).continuousAt_fderiv
      (by simp)).continuousWithinAt
  apply disk_centered_first_moment_of_second_moment hK hr hsub (hf.continuousOn.mono hKU)
    (⨍ y in K, f y) B
  apply local_logEnergy_centered_second_moment hK (hf.continuousOn.mono hKU) (hDf.mono hKU)
    hC hS (hsob f U (s.chart j).open_source hKU hf)
  intro H hH m
  have hc : ContinuousOn (fun x ↦ ‖fderiv ℝ f x‖ ^ 2 / (H ^ 2 + (f x - m) ^ 2))
      (closedBall 0 R) := ((hDf.norm.pow 2).div
        (continuousOn_const.add ((hf.continuousOn.sub continuousOn_const).pow 2))
        (fun x _ ↦ (show 0 < H ^ 2 + (f x - m) ^ 2 by positivity).ne')).mono hdom
  apply le_trans _ (hwj ε hε m H hH)
  exact setIntegral_mono_set ((hc.integrableOn_compact (isCompact_closedBall _ _)).mono_set
    ball_subset_closedBall) (.of_forall fun _ ↦ by positivity) (.of_forall hR)

/-- The centered L¹ estimate on fixed disks for every positive regularization. -/
theorem eventually_disk_logEnergy_oscillation (r : ℝ) (hr : 0 < r) :
    letI : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ B : ℝ, ∀ᶠ j in atTop, ∀ ε > 0,
      let v := regularizedLogEnergy (s.u j) (s.lam j) ε ∘ s.chart j
      (∫ x in ball (0 : Plane) r, |v x - ⨍ y in ball (0 : Plane) r, v y|) ≤ B := by
  let e := rectangleToPlane
  obtain ⟨b, hb⟩ := ((isCompact_closedBall (0 : Plane) r).image e.symm.continuous).isBounded.subset_ball 0
  have hb₀ : 0 < b := by
    have h := hb (mem_image_of_mem e.symm (mem_closedBall_self hr.le))
    simpa [mem_ball] using h
  let Q := Icc (-b) b ×ˢ Icc (-b) b
  let K := e '' Q
  have hQ : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have hK : IsCompact K := hQ.image e.continuous
  have hsub : ball (0 : Plane) r ⊆ K := by
    intro x hx
    refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
    have h := hb (mem_image_of_mem e.symm (ball_subset_closedBall hx))
    change dist (e.symm x) 0 < b at h
    rw [dist_zero_right, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs] at h
    exact ⟨⟨(abs_lt.mp h.1).1.le,(abs_lt.mp h.1).2.le⟩,
      ⟨(abs_lt.mp h.2).1.le,(abs_lt.mp h.2).2.le⟩⟩
  have hvol : volume.real K = (b - -b)^2 := by
    have hv : volume K = (volume : Measure (ℝ × ℝ)) Q := by
      have hp := rectangleToPlane_measurePreserving.measure_preimage hK.measurableSet.nullMeasurableSet
      simpa only [K, e, Set.preimage_image_eq _ rectangleToPlane.injective] using hp.symm
    rw [Measure.real, hv, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul]
    change volume.real (Icc (-b) b) * volume.real (Icc (-b) b) = _
    rw [Real.volume_real_Icc_of_le (by linarith), sq]
  apply s.disk_oscillation_of_enclosing_sobolev hr hK hsub (S := 2 * ‖e.toContinuousLinearMap‖ + 1)
    (by positivity)
  intro f U hU hKU hf
  have h := plane_square_integral_sub_mean_sq_le (by linarith : -b < b) hU f
    (hf.of_le (by simp)) hKU
  rw [setAverage_eq, smul_eq_mul, ← div_eq_inv_mul, hvol]
  have hn : 0 ≤ ∫ x in K, ‖fderiv ℝ f x‖ := integral_nonneg fun _ ↦ norm_nonneg _
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, h.trans ?_⟩
  change 4 * (‖e.toContinuousLinearMap‖ * (∫ x in K, ‖fderiv ℝ f x‖))^2 ≤ _
  rw [show (4 : ℝ) = 2^2 by norm_num, ← mul_pow, ← mul_assoc]
  exact pow_le_pow_left₀ (by positivity) (by gcongr; linarith) 2

/-- The normalized energies satisfy the uniform upper bound on all fixed disks
from Proposition 6.4. -/
theorem eventually_rescaledEnergy_le (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, ∀ᶠ j in atTop, ∀ x ∈ closedBall (0 : Plane) R, s.rescaledEnergy j x ≤ C := by
  let : RiemannianBundle (TangentSpace model : M → Type _) := ⟨g.toRiemannianMetric⟩
  apply s.eventually_rescaledEnergy_le_of_oscillation _ R hR
  intro r hr
  obtain ⟨A, hA⟩ := s.eventually_disk_logEnergy_oscillation r (zero_lt_one.trans_le hr)
  refine ⟨A, ?_⟩
  filter_upwards [hA, s.eventually_rescaled_energy, s.domains r, s.eigenvalue_limit.eventually_gt_atTop 0]
    with j hj hE hd hlam
  let k := s.scale j ^ 2 / s.lam j
  have hk : 0 < k := div_pos (sq_pos_of_pos (s.scale_pos j)) hlam
  let v := regularizedLogEnergy (s.u j) (s.lam j) k⁻¹ ∘ s.chart j
  let m := ⨍ y in ball (0 : Plane) r, v y
  refine ⟨Real.log k + m, ?_⟩
  have heq (x : Plane) (hx : x ∈ ball (0 : Plane) r) :
      Real.log (s.rescaledEnergy j x + 1) = Real.log k + v x := by
    let a := energy (s.lam j) (s.u j (s.chart j x)) (gradient (s.u j) (s.chart j x))
    have ha : 0 ≤ a := by dsimp [a, energy]; positivity
    have h := hE x (hd (ball_subset_closedBall hx))
    change s.rescaledEnergy j x = k * a at h
    rw [h]
    change Real.log (k * a + 1) = Real.log k + Real.log (a + k⁻¹)
    rw [← Real.log_mul hk.ne' (by positivity : 0 < a + k⁻¹).ne', mul_add, mul_inv_cancel₀ hk.ne']
  apply le_of_eq_of_le _ (hj k⁻¹ (inv_pos.mpr hk))
  apply setIntegral_congr_fun measurableSet_ball
  intro x hx
  change |Real.log (s.rescaledEnergy j x + 1) - (Real.log k + m)| = |v x - m|
  rw [heq x hx]
  ring_nf

end CriticalPoint.SphereWavelengthSequence
