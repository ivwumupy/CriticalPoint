module

public import CriticalPoint.Analysis.LogarithmicMeanGrowth
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.Tactic

/-! The circle selection in Gu–Yau, Lemma 7.1. -/

public section
open MeasureTheory Metric Real Set

namespace CriticalPoint

/-- A disk integral controls the circular integral on some circle in the outer
half-annulus. The radius can avoid any prescribed null set. -/
theorem exists_annular_circle_integral_le {f : ℂ → ℝ} {R : ℝ} (hR : 0 < R)
    (hf : IntegrableOn f (ball 0 (2 * R)) volume) (hn : ∀ z, 0 ≤ f z)
    {S : Set ℝ} (hS : volume S = 0) :
    ∃ r ∈ Ioo R (2 * R), r ∉ S ∧
      r * ((2 * π) * circleAverage f 0 r) ≤ (∫ z in ball 0 (2 * R), f z) / R := by
  let F (r : ℝ) := r * ((2 * π) * circleAverage f 0 r)
  have h2 : 0 < 2 * R := by positivity
  have hlt : R < 2 * R := by linarith
  obtain ⟨hi, he⟩ := disk_polar_formula h2 hf
  have hi' : IntegrableOn F (Ioo 0 (2 * R)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le h2.le).mp hi
  have hsub : Ioo R (2 * R) ⊆ Ioo 0 (2 * R) := Ioo_subset_Ioo hR.le le_rfl
  have hpos := measure_le_setAverage_pos (μ := volume)
    (s := Ioo R (2 * R)) (f := F) (by simp [hlt]) (by simp) (hi'.mono_set hsub)
  rw [← measure_sdiff_null hS] at hpos
  obtain ⟨r, ⟨hr, hb⟩, hs⟩ := nonempty_of_measure_ne_zero hpos.ne'
  refine ⟨r, hr, hs, hb.trans ?_⟩
  have hmass : volume.real (Ioo R (2 * R)) = R := by
    simp [Measure.real, two_mul, hR.le]
  rw [setAverage_eq, hmass, smul_eq_mul, ← div_eq_inv_mul, he,
    intervalIntegral.integral_of_le h2.le, integral_Ioc_eq_integral_Ioo]
  apply div_le_div_of_nonneg_right _ hR.le
  apply setIntegral_mono_set hi' _ (Filter.Eventually.of_forall hsub)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact mul_nonneg hx.1.le (mul_nonneg two_pi_pos.le
    (circleAverage_nonneg_of_nonneg fun y _ ↦ hn y))

/-- Jensen's inequality for the logarithmic disk mean. Values at energy zeros
can be assigned arbitrarily when that zero set has area zero. -/
theorem exp_diskMean_le_mean_energy {v E : ℂ → ℝ} {R : ℝ} (hR : 0 < R)
    (hv : IntegrableOn v (ball 0 R) volume) (hE : IntegrableOn E (ball 0 R) volume)
    (he : (exp ∘ v) =ᵐ[volume.restrict (ball 0 R)] E) :
    exp (diskMean v R) ≤ (∫ z in ball 0 R, E z) / (π * R ^ 2) := by
  have h := convexOn_exp.map_set_average_le continuous_exp.continuousOn isClosed_univ
    (measure_ball_pos volume (0 : ℂ) hR).ne' (measure_ball_lt_top ..).ne
    (Filter.Eventually.of_forall fun x ↦ mem_univ (v x)) hv (hE.congr he.symm)
  have hmass : volume.real (ball (0 : ℂ) R) = π * R ^ 2 := by
    simp [Measure.real, ENNReal.toReal_ofReal hR.le, mul_comm]
  have he' : (∫ x in ball 0 R, exp (v x)) = ∫ x in ball 0 R, E x := integral_congr_ae he
  simpa only [setAverage_eq, hmass, smul_eq_mul, ← div_eq_inv_mul, diskMean_eq_integral,
    he'] using h

private theorem circle_deviation_le {v F : ℂ → ℝ} {m r : ℝ} (hr : 0 < r)
    (hv : ∀ z ∈ sphere 0 r, DifferentiableAt ℝ v z)
    (hc : ContinuousOn F (sphere 0 r)) (hn : ∀ z, 0 ≤ F z)
    (habs : ∀ z ∈ sphere 0 r, |v z - m| ≤ F z)
    (hD : ∀ z ∈ sphere 0 r, ‖fderiv ℝ v z‖ * r ≤ 2 * F z)
    {z : ℂ} (hz : z ∈ sphere 0 r) :
    v z ≤ m + (1 + 4 * π) * circleAverage F 0 r := by
  let γ := circleMap 0 r
  have hγ (t : ℝ) : γ t ∈ sphere 0 r := by
    rw [← abs_of_pos hr, ← range_circleMap]
    exact mem_range_self t
  have hc' : Continuous (F ∘ γ) :=
    continuous_iff_continuousAt.mpr (fun t ↦
      ((hc _ (hγ t)).comp (continuous_circleMap 0 r).continuousAt.continuousWithinAt
        (fun s _ ↦ hγ s)).continuousAt Filter.univ_mem)
  have hv' : Differentiable ℝ (v ∘ γ) :=
    fun t ↦ (hv _ (hγ t)).comp t ((hasDerivAt_circleMap 0 r t).differentiableAt)
  let B (t : ℝ) := 2 * F (γ t)
  have hB : Continuous B := continuous_const.mul hc'
  have hd (t : ℝ) : ‖deriv (v ∘ γ) t‖ ≤ B t := by
    rw [((hv _ (hγ t)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_circleMap 0 r t)).deriv]
    apply ((fderiv ℝ v (γ t)).le_opNorm _).trans
    simpa [γ, norm_mul, abs_of_pos hr] using hD _ (hγ t)
  have hpair {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * π) :
      ‖v (γ b) - v (γ a)‖ ≤ ∫ t in 0..2 * π, B t := by
    apply (norm_sub_le_integral_of_norm_deriv_le_of_le (f := v ∘ γ) hab
      hv'.continuous.continuousOn hv'.differentiableOn
      (Filter.Eventually.of_forall fun t _ ↦ hd t) (hB.intervalIntegrable ..)).trans
    apply intervalIntegral.integral_mono_interval ha hab hb _ (hB.intervalIntegrable ..)
    exact Filter.Eventually.of_forall (fun t ↦ mul_nonneg (by norm_num) (hn _))
  rw [← abs_of_pos hr, ← image_circleMap_Ioc] at hz
  obtain ⟨a, ha, rfl⟩ := hz
  obtain ⟨b, hb, hbF⟩ := exists_le_setAverage (μ := volume) (f := F ∘ γ)
    (s := Ioo 0 (2 * π)) (by simp [pi_pos]) (measure_Ioo_lt_top.ne)
    (hc'.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  have hbF' : F (γ b) ≤ circleAverage F 0 r := by
    simpa [setAverage_eq, Measure.real, pi_pos.le, circleAverage_def, γ,
      intervalIntegral.integral_of_le two_pi_pos.le, integral_Ioc_eq_integral_Ioo,
      Function.comp_def] using hbF
  have hosc : ‖v (γ a) - v (γ b)‖ ≤ ∫ t in 0..2 * π, B t := by
    rcases le_total a b with h | h
    · rw [norm_sub_rev]
      exact hpair ha.1.le h hb.2.le
    · exact hpair hb.1.le h ha.2
  have hI : (∫ t in 0..2 * π, B t) = 4 * π * circleAverage F 0 r := by
    rw [circleAverage_def]
    simp [B, γ, intervalIntegral.integral_const_mul, smul_eq_mul, field]
    ring
  rw [hI, Real.norm_eq_abs] at hosc
  have hbv := (le_abs_self _).trans ((habs _ (hγ b)).trans hbF')
  change v (γ a) ≤ _
  linarith [le_abs_self (v (γ a) - v (γ b))]

/-- Gu–Yau, Lemma 7.1. A scale-invariant disk bound on the logarithmic
energy and its gradient supplies a circle disjoint from the exceptional set. -/
theorem exists_annular_log_energy_circle {v E : ℂ → ℝ} {D : Set ℂ} {R C : ℝ}
    (hR : 0 < R) (hD : (D ∩ closedBall 0 (2 * R)).Finite)
    (hs : ∀ z ∉ D, ContDiffAt ℝ 1 v z) (he : ∀ z ∉ D, exp (v z) = E z)
    (hv : IntegrableOn v (ball 0 (2 * R)) volume)
    (hE : IntegrableOn E (ball 0 (2 * R)) volume)
    (hi : IntegrableOn (fun z ↦ |v z - diskMean v (2 * R)| + R * ‖fderiv ℝ v z‖)
      (ball 0 (2 * R)) volume)
    (hbound : (∫ z in ball 0 (2 * R), |v z - diskMean v (2 * R)| + R * ‖fderiv ℝ v z‖)
      ≤ C * R ^ 2) :
    ∃ r ∈ Ioo R (2 * R), Disjoint (sphere 0 r) D ∧
      (∀ z ∈ sphere 0 r, E z ≤ exp ((1 + 4 * π) * C) * exp (diskMean v (2 * R))) ∧
      exp (diskMean v (2 * R)) ≤ (∫ z in ball 0 (2 * R), E z) / (π * (2 * R) ^ 2) := by
  let F (z : ℂ) := |v z - diskMean v (2 * R)| + R * ‖fderiv ℝ v z‖
  have hn (z : ℂ) : 0 ≤ F z := by dsimp [F]; positivity
  obtain ⟨r, hr, hex, hb⟩ := exists_annular_circle_integral_le (f := F) hR hi hn
    ((hD.image (fun z ↦ ‖z‖)).measure_zero volume)
  have hd : Disjoint (sphere (0 : ℂ) r) D := by
    apply disjoint_left.mpr
    intro x hx hxD
    have hx' : ‖x‖ = r := by simpa using hx
    exact hex ⟨x, ⟨hxD, by simpa [hx'] using hr.2.le⟩, hx'⟩
  have hreg (x : ℂ) (hx : x ∈ sphere 0 r) := hs x (disjoint_left.mp hd hx)
  have hnon := circleAverage_nonneg_of_nonneg (c := 0) (R := r) (fun z _ ↦ hn z)
  have hrad : R ≤ r * (2 * π) := hr.1.le.trans
    (le_mul_of_one_le_right (hR.trans hr.1).le (by linarith [pi_gt_three]))
  have havg : circleAverage F 0 r ≤ C := by
    have h := (le_div_iff₀ hR).mp hb
    change (∫ z in ball 0 (2 * R), F z) ≤ C * R ^ 2 at hbound
    have hh := mul_le_mul_of_nonneg_right hrad hnon
    have h' : (circleAverage F 0 r) * R ^ 2 ≤ C * R ^ 2 := by
      calc
        _ = (R * circleAverage F 0 r) * R := by ring
        _ ≤ ((r * (2 * π)) * circleAverage F 0 r) * R := mul_le_mul_of_nonneg_right hh hR.le
        _ ≤ _ := by simpa [mul_assoc] using h.trans hbound
    exact (le_of_mul_le_mul_right h' (by positivity))
  refine ⟨r, hr, hd, ?_, ?_⟩
  · intro z hz
    rw [← he z (disjoint_left.mp hd hz), ← exp_add]
    apply exp_le_exp.mpr
    have hc : ContinuousOn F (sphere 0 r) := fun x hx ↦
      (((hreg x hx).continuousAt.sub continuousAt_const).abs.add
        (continuousAt_const.mul ((hreg x hx).continuousAt_fderiv one_ne_zero).norm)).continuousWithinAt
    have h := circle_deviation_le (m := diskMean v (2 * R)) (hR.trans hr.1)
      (fun x hx ↦ (hreg x hx).differentiableAt one_ne_zero) hc hn
      (fun x _ ↦ le_add_of_nonneg_right (mul_nonneg hR.le (norm_nonneg _)))
      (fun x _ ↦ by dsimp [F]; nlinarith [abs_nonneg (v x - diskMean v (2 * R)),
        mul_le_mul_of_nonneg_left hr.2.le (norm_nonneg (fderiv ℝ v x))]) hz
    linarith [mul_le_mul_of_nonneg_left havg (show 0 ≤ 1 + 4 * π by positivity)]
  · apply exp_diskMean_le_mean_energy (by positivity) hv hE
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae (hD.countable.ae_notMem volume)] with z hz hzD
    exact he z (fun h ↦ hzD ⟨h, ball_subset_closedBall hz⟩)

end CriticalPoint
