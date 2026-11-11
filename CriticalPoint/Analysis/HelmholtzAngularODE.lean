module

public import CriticalPoint.Analysis.PolarLaplacianIdentity
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Tactic

/-! Radial derivatives of angular Fourier coefficients in Lemma A.10. -/

@[expose] public noncomputable section
open Complex MeasureTheory Set Filter
open scoped Real ContDiff Topology
namespace CriticalPoint

private abbrev mode := fourierCoeffOn Real.two_pi_pos (E := ℂ)

/-- Angular Fourier coefficient on a circle of radius `r` centered at zero. -/
def angularFourierMode (U : ℂ → ℝ) (m : ℤ) (r : ℝ) : ℂ :=
  fourierCoeffOn Real.two_pi_pos (fun t ↦ (U (circleMap 0 r t) : ℂ)) m

private def radialD (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  fderiv ℝ f p (1, 0)

private theorem radialD_smooth {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (radialD f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

private theorem radialD_spec {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (r t : ℝ) :
    HasDerivAt (fun s ↦ f (s,t)) (radialD f (r,t)) r := by
  exact (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r
    ((hasDerivAt_id r).prodMk (hasDerivAt_const r t))

private theorem mode_radial_derivative {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (r : ℝ) (m : ℤ) :
    HasDerivAt (fun s ↦ mode (fun t ↦ f (s,t)) m)
      (mode (fun t ↦ radialD f (r,t)) m) r := by
  let w := fun t : ℝ ↦ (fourier (-m) (t : AddCircle (2 * π - 0)) : ℂ)
  have hw : Continuous w := (fourier (-m)).continuous.comp (AddCircle.continuous_mk' _)
  let F (s t : ℝ) := w t * f (s,t)
  let D (s t : ℝ) := w t * radialD f (s,t)
  have hF (s : ℝ) : Continuous (F s) :=
    hw.mul (hf.continuous.comp (continuous_const.prodMk continuous_id))
  have hD : Continuous (Function.uncurry D) :=
    (hw.comp continuous_snd).mul (radialD_smooth hf).continuous
  have hDs (s : ℝ) : Continuous (D s) := hD.comp (continuous_const.prodMk continuous_id)
  obtain ⟨B,hB⟩ := ((isCompact_closedBall r 1).prod (isCompact_uIcc (a := 0) (b := 2*π)))
    |>.exists_bound_of_continuousOn hD.continuousOn
  have h := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume)
    (Metric.closedBall_mem_nhds r zero_lt_one) (Eventually.of_forall fun s ↦ (hF s).aestronglyMeasurable)
    ((hF r).intervalIntegrable 0 (2*π)) ((hDs r).aestronglyMeasurable)
    (Eventually.of_forall fun t ht s hs ↦ hB (s,t) ⟨hs,uIoc_subset_uIcc ht⟩)
    (intervalIntegrable_const (c := B)) (Eventually.of_forall fun t _ s _ ↦
      (radialD_spec hf s t).const_mul (w t))).2
  simpa only [mode, fourierCoeffOn_eq_integral, sub_zero, real_smul, smul_eq_mul,
    F, D, w] using h.const_mul ((1 / (2 * π) : ℝ) : ℂ)

private theorem smooth_mode (f : ℝ × ℝ → ℂ) (hf : ContDiff ℝ ∞ f) (m : ℤ) :
    ContDiff ℝ ∞ (fun r ↦ mode (fun t ↦ f (r,t)) m) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing f with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun r ↦
      (mode_radial_derivative hf r m).continuousAt)
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun r ↦ (mode_radial_derivative hf r m).differentiableAt, by simp, ?_⟩
    have he := funext fun r ↦ (mode_radial_derivative hf r m).deriv
    rw [he]
    exact ih _ (radialD_smooth hf)

private def polarU (U : ℂ → ℝ) (p : ℝ × ℝ) : ℂ := U (circleMap 0 p.1 p.2)

private theorem polarU_smooth {U : ℂ → ℝ} (hU : ContDiff ℝ ∞ U) :
    ContDiff ℝ ∞ (polarU U) := by
  unfold polarU circleMap
  apply ofRealCLM.contDiff.comp
  apply hU.comp
  exact contDiff_const.add ((ofRealCLM.contDiff.comp contDiff_fst).mul
    (Complex.contDiff_exp.comp ((ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)))

/-- Smoothness through the origin gives the endpoint conditions for the Wronskian. -/
theorem angularFourierMode_contDiff {U : ℂ → ℝ} (hU : ContDiff ℝ ∞ U) (m : ℤ) :
    ContDiff ℝ ∞ (angularFourierMode U m) :=
  smooth_mode (polarU U) (polarU_smooth hU) m

/-- At the center, the radial derivative of a Fourier coefficient is the
corresponding Fourier coefficient of the differential on the unit circle. -/
theorem angularFourierMode_hasDerivAt_zero {U : ℂ → ℝ} (hU : ContDiff ℝ ∞ U) (m : ℤ) :
    HasDerivAt (angularFourierMode U m)
      (angularFourierMode (fderiv ℝ U 0) m 1) 0 := by
  have h (t : ℝ) : radialD (polarU U) (0,t) =
      (fderiv ℝ U 0 (circleMap 0 1 t) : ℂ) := by
    have hγ : HasDerivAt (fun s : ℝ ↦ circleMap 0 s t) (circleMap 0 1 t) 0 := by
      simpa [circleMap] using (ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const (exp (t * I))
    have h' := (ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
      ((hU.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hγ))
    apply (radialD_spec (polarU_smooth hU) 0 t).unique
    simpa [polarU, Function.comp_def, circleMap] using h'
  change HasDerivAt (fun r ↦ mode (fun t ↦ (U (circleMap 0 r t) : ℂ)) m)
    (mode (fun t ↦ (fderiv ℝ U 0 (circleMap 0 1 t) : ℂ)) m) 0
  simpa only [h, polarU] using
    mode_radial_derivative (polarU_smooth hU) 0 m

private theorem mode_periodic_deriv {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hp : Function.Periodic f (2 * π)) (m : ℤ) :
    mode (deriv f) m = I * m * mode f m := by
  have hd := hf.differentiable (by simp)
  have hc := (contDiff_infty_iff_deriv.mp hf).2.continuous
  by_cases hm : m = 0
  · subst m
    rw [mode, fourierCoeffOn_eq_integral]
    simp only [neg_zero, fourier_zero, one_smul, sub_zero, Int.cast_zero, mul_zero, zero_mul]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ (hd x).hasDerivAt)
      (hc.intervalIntegrable _ _), hp.eq, sub_self, smul_zero]
  · have H := fourierCoeffOn_of_hasDerivAt Real.two_pi_pos hm
      (fun x _ ↦ (hd x).hasDerivAt) (hc.intervalIntegrable _ _)
    change mode f m = _ at H
    rw [hp.eq, sub_self, mul_zero, zero_sub] at H
    push_cast at H
    dsimp only [mode] at *
    rw [H]
    field_simp [Real.pi_ne_zero, hm, Complex.I_ne_zero]
    ring

private theorem mode_add {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (m : ℤ) :
    mode (fun t ↦ f t + g t) m = mode f m + mode g m := by
  let w (t : ℝ) := (fourier (-m) (t : AddCircle (2*π-0)) : ℂ)
  have hw : Continuous w := (fourier (-m)).continuous.comp (AddCircle.continuous_mk' _)
  simp only [mode, fourierCoeffOn_eq_integral, smul_eq_mul, real_smul, mul_add]
  rw [intervalIntegral.integral_add (f := fun t ↦ w t * f t) (g := fun t ↦ w t * g t)
    ((hw.mul hf).intervalIntegrable 0 (2*π)) ((hw.mul hg).intervalIntegrable 0 (2*π)), mul_add]

private theorem cast_deriv₂ {g : ℝ → ℝ} (h : ContDiff ℝ ∞ g) (x : ℝ) :
    deriv (deriv (fun t ↦ (g t : ℂ))) x = ↑(deriv (deriv g) x : ℝ) := by
  have hd (t : ℝ) := ofRealCLM.hasFDerivAt.comp_hasDerivAt t
    ((h.differentiable (by simp) t).hasDerivAt)
  rw [show deriv (fun t ↦ (g t : ℂ)) = fun t ↦ (↑(deriv g t : ℝ) : ℂ) from funext fun t ↦ (hd t).deriv]
  exact (ofRealCLM.hasFDerivAt.comp_hasDerivAt x
    (((contDiff_infty_iff_deriv.mp h).2.differentiable (by simp) x).hasDerivAt)).deriv

/-- The Fourier coefficients of a smooth Helmholtz solution satisfy the Bessel ODE. -/
theorem angularFourierMode_ode {U : ℂ → ℝ} (hU : ContDiff ℝ ∞ U)
    (he : ∀ z, -Laplacian.laplacian U z = U z) (m : ℤ) (r : ℝ) :
    (r : ℂ)^2 * deriv (deriv (angularFourierMode U m)) r +
      r * deriv (angularFourierMode U m) r + ((r : ℂ)^2 - (m : ℂ)^2) * angularFourierMode U m r = 0 := by
  let F := polarU U
  let G := radialD F
  let H := radialD G
  let f (t : ℝ) := F (r,t)
  have hF := polarU_smooth hU
  have hG := radialD_smooth hF
  have hH := radialD_smooth hG
  have hf : ContDiff ℝ ∞ f := hF.comp (contDiff_const.prodMk contDiff_id)
  have hdf := (contDiff_infty_iff_deriv.mp hf).2
  have hp : Function.Periodic f (2*π) := fun t ↦ by
    dsimp [f,F,polarU]
    rw [periodic_circleMap]
  have hp' : Function.Periodic (deriv f) (2*π) := fun t ↦ by
    rw [← deriv_comp_add_const, show (fun x ↦ f (x + 2*π)) = f from funext hp]
  have hmode := mode_periodic_deriv hdf hp' m
  rw [mode_periodic_deriv hf hp m] at hmode
  have h₁ : deriv (angularFourierMode U m) = fun s ↦ mode (fun t ↦ G (s,t)) m :=
    funext fun s ↦ (mode_radial_derivative hF s m).deriv
  have h₂ : deriv (deriv (angularFourierMode U m)) r = mode (fun t ↦ H (r,t)) m := by
    rw [h₁]
    exact (mode_radial_derivative hG r m).deriv
  have hpoint (t : ℝ) : (r : ℂ)^2 * H (r,t) + r * G (r,t) + deriv (deriv f) t =
      (-(r : ℂ)^2) * f t := by
    let v (s : ℝ) := U (circleMap 0 s t)
    let w (s : ℝ) := U (circleMap 0 r s)
    have hv : ContDiff ℝ ∞ v := hU.comp (by
      unfold circleMap
      exact contDiff_const.add (ofRealCLM.contDiff.mul contDiff_const))
    have hw : ContDiff ℝ ∞ w := hU.comp (by
      unfold circleMap
      exact contDiff_const.add (contDiff_const.mul
        (Complex.contDiff_exp.comp (ofRealCLM.contDiff.mul contDiff_const))))
    have hGr : G (r,t) = ↑(deriv v r : ℝ) :=
      (radialD_spec hF r t).unique (ofRealCLM.hasFDerivAt.comp_hasDerivAt r
        ((hv.differentiable (by simp) r).hasDerivAt))
    have hHr : H (r,t) = ↑(deriv (deriv v) r : ℝ) := by
      have heq : (fun s ↦ G (s,t)) = deriv (fun s ↦ (v s : ℂ)) :=
        funext fun s ↦ (radialD_spec hF s t).deriv.symm
      calc
        H (r,t) = deriv (fun s ↦ G (s,t)) r := (radialD_spec hG r t).deriv.symm
        _ = _ := by rw [heq, cast_deriv₂ hv]
    rw [hGr, hHr, show deriv (deriv f) t = ↑(deriv (deriv w) t : ℝ) from cast_deriv₂ hw t]
    have h := polar_laplacian_identity U hU r t
    change r^2 * deriv (deriv v) r + r * deriv v r + deriv (deriv w) t = _ at h
    change _ = (-(r : ℂ)^2) * (w t : ℂ)
    exact_mod_cast (show r^2 * deriv (deriv v) r + r * deriv v r + deriv (deriv w) t =
      -r^2 * w t by rw [h]; dsimp [w]; rw [← he]; ring)
  have heq := congrArg (fun g : ℝ → ℂ ↦ mode g m) (funext hpoint)
  have hcG : Continuous (fun t ↦ G (r,t)) := hG.continuous.comp (continuous_const.prodMk continuous_id)
  have hcH : Continuous (fun t ↦ H (r,t)) := hH.continuous.comp (continuous_const.prodMk continuous_id)
  have hc₂ := (contDiff_infty_iff_deriv.mp hdf).2.continuous
  rw [mode_add (f := fun t ↦ (r : ℂ)^2 * H (r,t) + r * G (r,t))
    ((continuous_const.mul hcH).add (continuous_const.mul hcG)) hc₂,
    mode_add (f := fun t ↦ (r : ℂ)^2 * H (r,t)) (g := fun t ↦ (r : ℂ)*G (r,t))
      (continuous_const.mul hcH) (continuous_const.mul hcG), hmode] at heq
  simp only [mode, fourierCoeffOn.const_mul] at heq
  rw [h₂,h₁]
  change _ + _ + _ * mode f m = 0
  have hh : I * (m : ℂ) * (I * m * mode f m) = -(m : ℂ)^2 * mode f m := by
    calc
      _ = I^2 * (m : ℂ)^2 * mode f m := by ring
      _ = _ := by rw [I_sq]; ring
  change _ + _ + I * (m : ℂ) * (I * m * mode f m) = _ at heq
  rw [hh] at heq
  linear_combination heq

end CriticalPoint
