module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Analysis.InnerProductSpace.Dual
public import CriticalPoint.Analysis.DiskCircleAverage
import Mathlib.Tactic

/-! The polar Fourier energy identity in Gu–Yau, Proposition 7.5. -/

@[expose] public noncomputable section
open Complex MeasureTheory Set Filter
open scoped Real Topology ContDiff

namespace CriticalPoint

private abbrev mode := fourierCoeffOn Real.two_pi_pos (E := ℂ)

/-- The angular Fourier coefficient on a Euclidean circle of radius `r`. -/
def polarFourierCoeff (E : ℂ → ℝ) (k : ℤ) (r : ℝ) : ℂ :=
  fourierCoeffOn Real.two_pi_pos (fun θ ↦ (E (circleMap 0 r θ) : ℂ)) k

private theorem mode_add_mul (f h : ℝ → ℂ) (hf : Continuous f) (hh : Continuous h)
    (a : ℂ) (k : ℤ) :
    mode (fun θ ↦ f θ + a * h θ) k = mode f k + a * mode h k := by
  simp only [mode, fourierCoeffOn_eq_integral, smul_eq_mul, real_smul]
  let w := fun θ : ℝ ↦ (fourier (-k) (θ : AddCircle (2 * π - 0)) : ℂ)
  have hw : Continuous w := (fourier (-k)).continuous.comp (AddCircle.continuous_mk' _)
  change ((1 / (2 * π - 0) : ℝ) : ℂ) * (∫ θ in 0..2*π, w θ * (f θ + a * h θ)) = _
  have heq (θ : ℝ) : w θ * (f θ + a * h θ) = w θ * f θ + a * (w θ * h θ) := by ring
  simp_rw [heq]
  rw [intervalIntegral.integral_add (f := fun θ ↦ w θ * f θ) (g := fun θ ↦ a * (w θ * h θ))
    ((hw.mul hf).intervalIntegrable _ _)
    ((continuous_const.mul (hw.mul hh)).intervalIntegrable _ _), intervalIntegral.integral_const_mul]
  dsimp [w]
  ring

theorem fourierCoeffOn_angular_derivative (f h : ℝ → ℂ)
    (hf : ∀ θ, HasDerivAt f (h θ) θ) (hh : Continuous h) (hp : f (2*π) = f 0) (k : ℤ) :
    fourierCoeffOn Real.two_pi_pos h k = I * k * fourierCoeffOn Real.two_pi_pos f k := by
  change mode h k = I * k * mode f k
  by_cases hk : k = 0
  · subst k
    rw [mode, fourierCoeffOn_eq_integral]
    simp only [neg_zero, fourier_zero, one_smul, sub_zero,
      Int.cast_zero, mul_zero, zero_mul]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hf θ)
      (hh.intervalIntegrable _ _), hp, sub_self, smul_zero]
  · have hv := fourierCoeffOn_of_hasDerivAt Real.two_pi_pos hk
      (fun θ _ ↦ hf θ) (hh.intervalIntegrable _ _)
    change mode f k = _ at hv
    rw [hp, sub_self, mul_zero, zero_sub] at hv
    push_cast at hv
    dsimp only [mode] at *
    rw [hv]
    field_simp [Real.pi_ne_zero, hk, Complex.I_ne_zero]
    ring

private theorem polar_mode_derivative (E : ℂ → ℝ) (hE : ContDiff ℝ 1 E) (k : ℤ) (r : ℝ) :
    HasDerivAt (polarFourierCoeff E k)
      (mode (fun θ ↦ (fderiv ℝ E (circleMap 0 r θ) (circleMap 0 1 θ) : ℂ)) k) r := by
  let w := fun θ : ℝ ↦ (fourier (-k) (θ : AddCircle (2 * π - 0)) : ℂ)
  let F (s θ : ℝ) := w θ * (E (circleMap 0 s θ) : ℂ)
  let D (s θ : ℝ) := w θ * (fderiv ℝ E (circleMap 0 s θ) (circleMap 0 1 θ) : ℂ)
  have hw : Continuous w := (fourier (-k)).continuous.comp (AddCircle.continuous_mk' _)
  have hF (s : ℝ) : Continuous (F s) :=
    hw.mul (continuous_ofReal.comp (hE.continuous.comp (continuous_circleMap _ _)))
  have hc : Continuous (fun p : ℝ × ℝ ↦ circleMap 0 p.1 p.2) := by
    unfold circleMap
    fun_prop
  have hd : Continuous (Function.uncurry D) := by
    exact (hw.comp continuous_snd).mul (continuous_ofReal.comp
      (((hE.continuous_fderiv (by norm_num)).comp hc).clm_apply
        ((continuous_circleMap _ _).comp continuous_snd)))
  have hds (s : ℝ) : Continuous (D s) :=
    hd.comp (continuous_const.prodMk continuous_id)
  obtain ⟨B, hB⟩ := ((isCompact_closedBall r 1).prod (isCompact_uIcc (a := 0) (b := 2*π)))
    |>.exists_bound_of_continuousOn hd.continuousOn
  have hder (θ s : ℝ) : HasDerivAt (fun v ↦ F v θ) (D s θ) s := by
    have hline : HasDerivAt (fun v : ℝ ↦ circleMap 0 v θ) (circleMap 0 1 θ) s := by
      simpa [circleMap] using (ofRealCLM.hasDerivAt (x := s)).mul_const (exp (↑θ * I))
    exact ((ofRealCLM.hasFDerivAt.comp_hasDerivAt s
      ((hE.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt s hline))).const_mul _
  have h := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (Metric.closedBall_mem_nhds r zero_lt_one) (Eventually.of_forall fun s ↦ (hF s).aestronglyMeasurable)
    ((hF r).intervalIntegrable 0 (2*π)) ((hds r).aestronglyMeasurable)
    (Eventually.of_forall fun θ ht s hs ↦ hB (s, θ) ⟨hs, uIoc_subset_uIcc ht⟩)
    (intervalIntegrable_const (c := B)) (Eventually.of_forall fun θ _ s _ ↦ hder θ s)).2
  change HasDerivAt (fun s ↦ mode (fun θ ↦ (E (circleMap 0 s θ) : ℂ)) k) _ r
  simpa only [mode, fourierCoeffOn_eq_integral, real_smul, smul_eq_mul,
    F, D, w] using h.const_mul ((1 / (2 * π - 0) : ℝ) : ℂ)

theorem rotated_covector_norm (L : ℂ →L[ℝ] ℝ) (z : ℂ) (hz : ‖z‖ = 1) :
    (L z)^2 + (L (z*I))^2 = ‖L‖^2 := by
  let v := (InnerProductSpace.toDual ℝ ℂ).symm L
  have h (w : ℂ) : L w = (w * star v).re := by
    have hh : inner ℝ v w = L w := InnerProductSpace.toDual_symm_apply
    rw [← hh]
    rfl
  have hv : ‖v‖ = ‖L‖ := (InnerProductSpace.toDual ℝ ℂ).symm.norm_map L
  rw [h, h, mul_right_comm z I, mul_I_re, neg_sq, ← Complex.sq_norm_sub_sq_re]
  rw [norm_mul, norm_star, hz, one_mul, hv]
  ring

/-- Proposition 7.5. The radial Fourier coefficients of a real C¹ energy
recover the angular mean of its squared gradient at every positive radius. -/
theorem polar_energy_parseval (E : ℂ → ℝ) (hE : ContDiff ℝ 1 E) (r : ℝ) (hr : 0 < r) :
    HasSum (fun k : ℤ ↦ ‖deriv (polarFourierCoeff E k) r -
        (k : ℂ) / r * polarFourierCoeff E k r‖^2)
      ((2*π)⁻¹ * ∫ θ in 0..2*π, ‖fderiv ℝ E (circleMap 0 r θ)‖^2) := by
  let p := circleMap 0 r
  let e := circleMap 0 1
  let L := fun θ ↦ fderiv ℝ E (p θ)
  let f := fun θ ↦ (E (p θ) : ℂ)
  let A := fun θ ↦ (L θ (e θ) : ℂ)
  let B := fun θ ↦ (L θ (p θ * I) : ℂ)
  let F := fun θ ↦ A θ + (I / r) * B θ
  have hp := continuous_circleMap 0 r
  have he := continuous_circleMap 0 1
  have hL : Continuous L := (hE.continuous_fderiv (by norm_num)).comp hp
  have hA : Continuous A := continuous_ofReal.comp (hL.clm_apply he)
  have hB : Continuous B := continuous_ofReal.comp (hL.clm_apply (hp.mul continuous_const))
  have hF : Continuous F := hA.add (continuous_const.mul hB)
  have hper : f (2*π) = f 0 := by
    dsimp [f, p]
    rw [← zero_add (2*π), periodic_circleMap _ _]
  have hd (θ : ℝ) : HasDerivAt f (B θ) θ :=
    ofRealCLM.hasFDerivAt.comp_hasDerivAt θ ((hE.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt
      θ (hasDerivAt_circleMap _ _ _))
  have hc (k : ℤ) : mode F k = deriv (polarFourierCoeff E k) r -
      (k : ℂ) / r * polarFourierCoeff E k r := by
    rw [mode_add_mul A B hA hB, (polar_mode_derivative E hE k r).deriv,
      show mode B k = I * k * mode f k from fourierCoeffOn_angular_derivative f B hd hB hper k]
    change _ = mode A k - ↑k / (r : ℂ) * mode f k
    field_simp [hr.ne']
    linear_combination (k : ℂ) * mode f k * Complex.I_sq
  have hn (θ : ℝ) : ‖F θ‖^2 = ‖L θ‖^2 := by
    have hpr : p θ * I = r • (e θ * I) := by simp [p,e,circleMap, real_smul, mul_assoc]
    have hval : F θ = (L θ (e θ) : ℂ) + (L θ (e θ * I) : ℂ) * I := by
      dsimp only [F,A,B]
      rw [hpr, map_smul, smul_eq_mul, ofReal_mul]
      field_simp [hr.ne']
    rw [hval, Complex.sq_norm, normSq_apply]
    simpa [sq] using rotated_covector_norm (L θ) (e θ) (by simp [e])
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := 0) (b := 2*π)).exists_bound_of_continuousOn hF.continuousOn
  have hmem : MemLp F 2 (volume.restrict (Ioc 0 (2*π))) :=
    MemLp.of_bound hF.aestronglyMeasurable K ((ae_restrict_mem measurableSet_Ioc).mono
      (fun θ hθ ↦ hK θ (Ioc_subset_Icc_self hθ)))
  have hs := hasSum_sq_fourierCoeffOn Real.two_pi_pos hmem
  simpa only [← hc, mode, sub_zero, smul_eq_mul, hn, L, p] using hs

/-- Integrating Proposition 7.5 with the radial Jacobian gives the full
Dirichlet energy on the disk. The equality on positive radii suffices even
when the totalized coefficient multiplier has a different value at zero. -/
theorem disk_integral_polar_energy_parseval (E : ℂ → ℝ) (hE : ContDiff ℝ 1 E)
    {R : ℝ} (hR : 0 < R) :
    (∫ z in Metric.ball (0 : ℂ) R, ‖fderiv ℝ E z‖^2) =
      (2*π) * ∫ r in 0..R, r * ∑' k : ℤ, ‖deriv (polarFourierCoeff E k) r -
        (k : ℂ) / r * polarFourierCoeff E k r‖^2 := by
  let G := fun z ↦ ‖fderiv ℝ E z‖^2
  have hG : Continuous G := (hE.continuous_fderiv (by norm_num)).norm.pow 2
  have hGI : IntegrableOn G (Metric.ball 0 R) volume :=
    (hG.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) R)).mono_set
      Metric.ball_subset_closedBall
  rw [(disk_polar_formula hR hGI).2, ← intervalIntegral.integral_const_mul]
  simp only [intervalIntegral.integral_of_le hR.le, integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r hr
  have h := (polar_energy_parseval E hE r hr.1).tsum_eq
  change _ = Real.circleAverage G 0 r at h
  dsimp only
  rw [h]
  ring

end CriticalPoint
