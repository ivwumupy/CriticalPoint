module

public import CriticalPoint.Analysis.BesselRadialRecurrence
public import CriticalPoint.Analysis.EnergyDecayBootstrap
public import CriticalPoint.Analysis.HelmholtzBesselExpansion
public import CriticalPoint.Analysis.PolarEnergyParseval
import Mathlib.Tactic

/-! Disk Parseval identity and the integral estimate (7.8) in Proposition 7.8. -/

public noncomputable section
open Complex MeasureTheory Set Filter
open scoped ContDiff Real Topology
namespace CriticalPoint

private def angularWeight (m : ℤ) (r : ℝ) : ℝ :=
  ‖besselJ m r‖^2 + (‖besselJ (m-1 : ℤ) r‖^2 + ‖besselJ (m+1 : ℤ) r‖^2)/2

private theorem continuous_weight (m : ℤ) : Continuous (angularWeight m) := by
  have h (k : ℤ) : Continuous (fun r : ℝ ↦ ‖besselJ k r‖^2) :=
    (((continuous_iff_continuousAt.mpr fun z ↦ (analyticAt_besselJ_int k z).continuousAt).comp
      continuous_ofReal).norm).pow 2
  exact (h m).add (((h (m-1)).add (h (m+1))).div_const 2)

private theorem gradient_mode {U : ℂ → ℝ} {c : ℤ → ℂ}
    (hc : ∀ m r, 0 ≤ r → angularFourierMode U m r = c m * besselJ m r)
    (m : ℤ) {r : ℝ} (hr : 0 < r) :
    deriv (polarFourierCoeff U m) r - (m : ℂ)/r * polarFourierCoeff U m r =
      -(c m * besselJ (m+1 : ℤ) r) := by
  have hreal (k : ℤ) (x : ℝ) : ((besselJ k x).re : ℂ) = besselJ k x := by
    rw [besselJ_eq_integral_cos, ofReal_re]
  have hd := ofRealCLM.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_besselJ_re_adjacent m r)
  have hd' : HasDerivAt (fun s : ℝ ↦ c m * besselJ m s)
      (c m * ((besselJ (m-1 : ℤ) r - besselJ (m+1 : ℤ) r)/2)) r := by
    simpa only [Function.comp_def, ofRealCLM_apply, ofReal_div, ofReal_sub, ofReal_ofNat,
      hreal] using hd.const_mul (c m)
  have he : polarFourierCoeff U m =ᶠ[𝓝 r] fun s : ℝ ↦ c m * besselJ m s :=
    (lt_mem_nhds hr).mono fun s hs ↦ hc m s hs.le
  have ha := congrArg Complex.ofReal (besselJ_re_adjacent_sum m r)
  simp only [ofReal_mul, ofReal_add, ofReal_ofNat, ofReal_intCast, hreal] at ha
  rw [he.deriv_eq, hd'.deriv, show polarFourierCoeff U m r = _ from hc m r hr.le]
  field_simp [hr.ne']
  linear_combination c m * ha

private theorem circle_bessel_energy {U : ℂ → ℝ} (hU : ContDiff ℝ 1 U) {c : ℤ → ℂ}
    (hc : ∀ m r, 0 ≤ r → angularFourierMode U m r = c m * besselJ m r)
    (hsym : ∀ m, c (-m) = (-1 : ℂ)^m * star (c m)) {r : ℝ} (hr : 0 < r) :
    HasSum (fun m ↦ ‖c m‖^2 * angularWeight m r)
      (Real.circleAverage (fun z ↦ U z ^ 2 + ‖fderiv ℝ U z‖^2) 0 r) := by
  let f := fun θ ↦ (U (circleMap 0 r θ) : ℂ)
  have hf : Continuous f := continuous_ofReal.comp (hU.continuous.comp (continuous_circleMap _ _))
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := 0) (b := 2*π)).exists_bound_of_continuousOn hf.continuousOn
  have hL : MemLp f 2 (volume.restrict (Ioc 0 (2*π))) := MemLp.of_bound hf.aestronglyMeasurable B
    ((ae_restrict_mem measurableSet_Ioc).mono fun θ hθ ↦ hB θ (Ioc_subset_Icc_self hθ))
  have hv : HasSum (fun m ↦ ‖c m‖^2 * ‖besselJ m r‖^2)
      (Real.circleAverage (fun z ↦ U z ^ 2) 0 r) := by
    have h := hasSum_sq_fourierCoeffOn Real.two_pi_pos hL
    change HasSum (fun m ↦ ‖angularFourierMode U m r‖^2) _ at h
    simp only [hc _ _ hr.le, norm_mul, mul_pow, sub_zero, smul_eq_mul, f,
      norm_real, Real.norm_eq_abs, sq_abs] at h
    exact h
  let G := fun z ↦ ‖fderiv ℝ U z‖^2
  have hp : HasSum (fun m : ℤ ↦ ‖c m‖^2 * ‖besselJ (m+1 : ℤ) r‖^2)
      (Real.circleAverage G 0 r) := by
    change HasSum _ ((2*π)⁻¹ * ∫ θ in 0..2*π, ‖fderiv ℝ U (circleMap 0 r θ)‖^2)
    simpa only [gradient_mode hc _ hr, norm_neg, norm_mul, mul_pow] using polar_energy_parseval U hU r hr
  have hn : HasSum (fun m : ℤ ↦ ‖c m‖^2 * ‖besselJ (m-1 : ℤ) r‖^2)
      (Real.circleAverage G 0 r) := by
    apply ((Equiv.neg ℤ).hasSum_iff.mpr hp).congr_fun
    intro m
    symm
    change ‖c (-m)‖^2 * ‖besselJ (-m+1 : ℤ) r‖^2 = _
    rw [hsym, show -m+1 = -(m-1) by omega, Int.cast_neg, besselJ_neg_int]
    simp
  have hG : Continuous G := (hU.continuous_fderiv (by simp)).norm.pow 2
  change HasSum _ (Real.circleAverage (fun z ↦ (U ^ 2) z + G z) 0 r)
  rw [Real.circleAverage_fun_add ((hU.continuous.pow 2).continuousOn.circleIntegrable hr.le)
    (hG.continuousOn.circleIntegrable hr.le)]
  convert hv.add ((hn.add hp).mul_left (1/2 : ℝ)) using 1
  · funext m
    dsimp [angularWeight]
    ring
  · change Real.circleAverage (fun z ↦ U z ^ 2) 0 r + Real.circleAverage G 0 r = _
    ring

/-- The angular Parseval sum at a fixed positive radius, including both adjacent
modes of the gradient. -/
theorem hasSum_circle_bessel_energy {U : ℂ → ℝ} (hU : ContDiff ℝ 1 U) {c : ℤ → ℂ}
    (hc : ∀ m r, 0 ≤ r → angularFourierMode U m r = c m * besselJ m r)
    (hsym : ∀ m, c (-m) = (-1 : ℂ)^m * star (c m)) {r : ℝ} (hr : 0 < r) :
    HasSum (fun m ↦ ‖c m‖^2 * (‖besselJ m r‖^2 +
      (‖besselJ (m-1 : ℤ) r‖^2 + ‖besselJ (m+1 : ℤ) r‖^2)/2))
      (Real.circleAverage (fun z ↦ U z ^ 2 + ‖fderiv ℝ U z‖^2) 0 r) :=
  circle_bessel_energy hU hc hsym hr

/-- The full disk energy equals the sum of the three radial Bessel weights, including
the angular factor of `2π`. The summation converges without any coefficient-head bound. -/
theorem hasSum_disk_bessel_energy {U : ℂ → ℝ} (hU : ContDiff ℝ 1 U) {c : ℤ → ℂ}
    (hc : ∀ m r, 0 ≤ r → angularFourierMode U m r = c m * besselJ m r)
    (hsym : ∀ m, c (-m) = (-1 : ℂ)^m * star (c m)) {R : ℝ} (hR : 0 < R) :
    HasSum (fun m ↦ (2*π) * (‖c m‖^2 * besselDiskEnergyWeight m R))
      (∫ z in Metric.ball (0 : ℂ) R, U z^2 + ‖fderiv ℝ U z‖^2) := by
  let E := fun z ↦ U z^2 + ‖fderiv ℝ U z‖^2
  have hE : Continuous E := (hU.continuous.pow 2).add ((hU.continuous_fderiv (by simp)).norm.pow 2)
  have hi : IntegrableOn E (Metric.ball 0 R) volume :=
    (hE.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) R)).mono_set
      Metric.ball_subset_closedBall
  obtain ⟨hI, hdisk⟩ := disk_polar_formula hR hi
  let F (m : ℤ) (r : ℝ) := (2*π) * (‖c m‖^2 * (r * angularWeight m r))
  let A (r : ℝ) := r * ((2*π) * Real.circleAverage E 0 r)
  have hF (m : ℤ) : Continuous (F m) :=
    continuous_const.mul (continuous_const.mul (continuous_id.mul (continuous_weight m)))
  have hs (r : ℝ) (hr : 0 < r) : HasSum (fun m ↦ F m r) (A r) := by
    convert (circle_bessel_energy hU hc hsym hr).mul_left (r*(2*π)) using 1
    · funext m; dsimp [F]; ring
    · dsimp [A,E]; ring
  have hpos {r : ℝ} (hr : r ∈ uIoc 0 R) : 0 < r := (uIoc_of_le hR.le ▸ hr).1
  have hb : IntervalIntegrable (fun r ↦ ∑' m, F m r) volume 0 R :=
    hI.congr_ae (ae_restrict_of_forall_mem measurableSet_uIoc fun r hr ↦ (hs r (hpos hr)).tsum_eq.symm)
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence (F := F) (f := A) F
    (fun m ↦ (hF m).aestronglyMeasurable)
    (fun m ↦ ae_of_all _ fun r hr ↦ by
      have := hpos hr
      dsimp [F,angularWeight]
      rw [abs_of_nonneg (by positivity)])
    (ae_of_all _ fun r hr ↦ (hs r (hpos hr)).summable) hb
    (ae_of_all _ fun r hr ↦ hs r (hpos hr))
  change HasSum _ (∫ z in Metric.ball (0 : ℂ) R, E z)
  rw [hdisk]
  apply h.congr_fun
  intro m
  simp only [F, intervalIntegral.integral_const_mul, besselDiskEnergyWeight_eq, angularWeight]

/-- Estimate (7.8) with the exponent supplied by the coefficient-head bound. -/
theorem disk_bessel_energy_of_coefficient_heads {U : ℂ → ℝ} (hU : ContDiff ℝ 1 U)
    {c : ℤ → ℂ} (hc : ∀ m r, 0 ≤ r → angularFourierMode U m r = c m * besselJ m r)
    (hsym : ∀ m, c (-m) = (-1 : ℂ)^m * star (c m)) {δ A : ℝ} (hδ : δ ≤ 2) (hA : 0 ≤ A)
    (hhead : ∀ M : ℝ, 1 ≤ M → ∀ T : Finset ℤ, (∀ m ∈ T, |(m:ℝ)| ≤ M) →
      ∑ m ∈ T, ‖c m‖^2 ≤ A * M^δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R →
      (∫ z in Metric.ball (0 : ℂ) R, U z^2 + ‖fderiv ℝ U z‖^2) ≤ C * R^(1+2*δ) := by
  obtain ⟨C,hC,hbound⟩ := bessel_disk_energy_of_coefficient_heads c hδ hA hhead
  refine ⟨(2*π)*C, by positivity, fun R hR ↦ ?_⟩
  apply le_of_tendsto (hasSum_disk_bessel_energy hU hc hsym (zero_lt_one.trans_le hR))
  apply Eventually.of_forall
  intro T
  rw [← Finset.mul_sum, mul_assoc (2*π) C]
  exact mul_le_mul_of_nonneg_left (hbound R hR T) (by positivity)

end CriticalPoint
