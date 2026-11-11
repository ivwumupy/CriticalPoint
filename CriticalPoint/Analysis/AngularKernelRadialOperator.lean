module

public import CriticalPoint.Analysis.AngularKernelOuterBound
import CriticalPoint.Analysis.BesselODE
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Tactic

/-! The radial Bessel operator on the recovery kernels of Lemma A.8. -/

@[expose] public noncomputable section
open Set Filter Real Complex MeasureTheory
open scoped Topology

namespace CriticalPoint

private theorem angle_deriv {F G : ℝ → ℝ → ℂ} (hF : ∀ r, Continuous (F r))
    (hG : Continuous (Function.uncurry G))
    (hd : ∀ r t, HasDerivAt (fun s ↦ F s t) (G r t) r) (r : ℝ) :
    HasDerivAt (fun s ↦ ∫ t in (0:ℝ)..π/2, F s t) (∫ t in (0:ℝ)..π/2, G r t) r := by
  obtain ⟨B,hB⟩ := ((isCompact_closedBall r 1).prod (isCompact_uIcc (a := 0) (b := π/2)))
    |>.exists_bound_of_continuousOn hG.continuousOn
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.closedBall_mem_nhds r zero_lt_one) (Eventually.of_forall fun s ↦ (hF s).aestronglyMeasurable)
    ((hF r).intervalIntegrable ..) (hG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun t ht s hs ↦ hB (s,t) ⟨hs,uIoc_subset_uIcc ht⟩)
    (intervalIntegrable_const (c := B)) (Eventually.of_forall fun t _ s _ ↦ hd s t)).2

/-- The Bessel equation inserts the multiplier `4 sin² t` into the kernel's angular integral. -/
theorem angularRecoveryKernel_radial_eq (m j : ℤ) (r : ℝ) (hr : r ≠ 0) :
    deriv (deriv (angularRecoveryKernel m j)) r + (r:ℂ)⁻¹ * deriv (angularRecoveryKernel m j) r +
        (4 - ((m+j-3:ℤ):ℂ)^2/(r:ℂ)^2)*angularRecoveryKernel m j r =
      32 * ∫ t in (0:ℝ)..π/2, besselJ (m+j-3 : ℤ) (↑(2*r*Real.cos t)) *
        ((Real.sin t^3 * Real.cos t^2 * Real.cos (((m-j:ℤ):ℝ)*t) : ℝ):ℂ) := by
  let k := m+j-3
  let J (x : ℝ) := besselJ k x
  let a (t : ℝ) := 2*Real.cos t
  let w (t : ℝ) : ℂ := ((Real.sin t * Real.cos t^2 * Real.cos (((m-j:ℤ):ℝ)*t) : ℝ):ℂ)
  let F (s t : ℝ) := J (s*a t)*w t
  let D (s t : ℝ) := deriv J (s*a t)*(a t:ℂ)*w t
  let H (s t : ℝ) := deriv (deriv J) (s*a t)*(a t:ℂ)^2*w t
  have hJ : ContDiff ℝ 2 J := by
    have h : ContDiff ℂ 2 (besselJ (k:ℂ)) :=
      contDiff_iff_contDiffAt.mpr fun z ↦ (analyticAt_besselJ_int k z).contDiffAt
    exact (h.restrict_scalars ℝ).comp ofRealCLM.contDiff
  have hJd : ContDiff ℝ 1 (deriv J) := hJ.deriv'
  have hJdd : Continuous (deriv (deriv J)) := (hJd.deriv' (n := 0)).continuous
  have ha : Continuous a := by dsimp [a]; fun_prop
  have hw : Continuous w := by dsimp [w]; fun_prop
  have hF (s : ℝ) : Continuous (F s) := (hJ.continuous.comp (continuous_const.mul ha)).mul hw
  have hD : Continuous (Function.uncurry D) :=
    (((hJd.continuous.comp (continuous_fst.mul (ha.comp continuous_snd))).mul
      (continuous_ofReal.comp (ha.comp continuous_snd))).mul (hw.comp continuous_snd))
  have hH : Continuous (Function.uncurry H) :=
    (((hJdd.comp (continuous_fst.mul (ha.comp continuous_snd))).mul
      ((continuous_ofReal.comp (ha.comp continuous_snd)).pow 2)).mul (hw.comp continuous_snd))
  have dF (s t : ℝ) : HasDerivAt (fun x ↦ F x t) (D s t) s := by
    convert ((((hJ.differentiable (by norm_num)) _).hasDerivAt.scomp s
      ((hasDerivAt_id s).mul_const (a t))).mul_const (w t)) using 1
    · rfl
    · dsimp [D]; simp only [one_mul]; ring
  have dD (s t : ℝ) : HasDerivAt (fun x ↦ D x t) (H s t) s := by
    convert (((((hJd.differentiable (by norm_num)) _).hasDerivAt.scomp s
      ((hasDerivAt_id s).mul_const (a t))).mul_const (a t:ℂ)).mul_const (w t)) using 1
    · rfl
    · dsimp [H]; simp only [one_mul]; ring
  have hEq : angularRecoveryKernel m j = fun x ↦ 8 * ∫ t in (0:ℝ)..π/2, F x t := by
    funext x
    rw [angularRecoveryKernel, show angularKernelProfile (m-j) =
      fun ρ ↦ ((ρ * Real.cos (((m-j:ℤ):ℝ) * Real.arccos (ρ/2)) : ℝ):ℂ) from rfl,
      hankelTransform_angularKernel]
    simp only [F,w,J,k,a,show ∀ t, x*(2*Real.cos t) = 2*x*Real.cos t by intro t; ring]
  have hEqD : deriv (angularRecoveryKernel m j) = fun x ↦ 8 * ∫ t in (0:ℝ)..π/2, D x t := by
    rw [hEq]; exact funext fun x ↦ ((angle_deriv hF hD dF x).const_mul 8).deriv
  have hEqH := ((angle_deriv (fun s ↦ hD.comp (continuous_const.prodMk continuous_id)) hH dD r).const_mul 8).deriv
  change deriv (fun x ↦ 8 * ∫ t in (0:ℝ)..π/2, D x t) r = _ at hEqH
  rw [hEqD,hEqH,hEq]
  have hDI : IntervalIntegrable (D r) volume 0 (π/2) :=
    (hD.comp ((continuous_const (y := r)).prodMk continuous_id)).intervalIntegrable ..
  have hHI : IntervalIntegrable (H r) volume 0 (π/2) :=
    (hH.comp ((continuous_const (y := r)).prodMk continuous_id)).intervalIntegrable ..
  have hFI := (hF r).intervalIntegrable (μ := volume) 0 (π/2)
  change 8*(∫ t in (0:ℝ)..π/2,H r t) + (r:ℂ)⁻¹*(8*∫ t in (0:ℝ)..π/2,D r t) +
      (4-(k:ℂ)^2/(r:ℂ)^2)*(8*∫ t in (0:ℝ)..π/2,F r t) = _
  rw [← mul_assoc,← mul_assoc,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hHI.const_mul 8) (hDI.const_mul _),
    ← intervalIntegral.integral_add ((hHI.const_mul 8).add (hDI.const_mul _)) (hFI.const_mul _)]
  apply intervalIntegral.integral_congr
  intro t ht
  have he := besselJ_int_radial_ode k (r*a t)
  change (↑(r*a t):ℂ)^2*deriv (deriv J) (r*a t) + (↑(r*a t):ℂ)*deriv J (r*a t) +
    ((↑(r*a t):ℂ)^2-(k:ℂ)^2)*J (r*a t) = 0 at he
  rw [Complex.ofReal_mul] at he
  have hwave : (a t:ℂ)^2 + 4*(Real.sin t:ℂ)^2 = 4 := by
    have h : (a t)^2 + 4*Real.sin t^2 = 4 := by dsimp [a]; nlinarith [Real.sin_sq_add_cos_sq t]
    simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat] using
      congrArg (fun x : ℝ ↦ (x:ℂ)) h
  have harg : 2*r*Real.cos t = r*a t := by dsimp [a]; ring
  dsimp only
  rw [harg]
  change 8*H r t + (_)*D r t + (_)*F r t = 32* (J (r*a t)*_)
  dsimp only [H,D,F]
  have hs : ((Real.sin t^3 * Real.cos t^2 * Real.cos (((m-j:ℤ):ℝ)*t) : ℝ):ℂ) =
      (Real.sin t:ℂ)^2*w t := by dsimp [w]; push_cast; ring
  rw [hs]
  field_simp [Complex.ofReal_ne_zero.mpr hr]
  linear_combination 8*w t*he - 8*(r:ℂ)^2*J (r*a t)*w t*hwave

end CriticalPoint
