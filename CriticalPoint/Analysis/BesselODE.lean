module

public import CriticalPoint.Analysis.BesselAngularIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Tactic

/-! The integer-order Bessel equation and regular solution used in Lemma A.10. -/

public section
open MeasureTheory Filter Set Complex Real
open scoped Topology

namespace CriticalPoint

private theorem deriv_angle_integral {F D : ℝ → ℝ → ℝ}
    (hF : ∀ r, Continuous (F r)) (hD : Continuous (Function.uncurry D))
    (hd : ∀ r t, HasDerivAt (fun s ↦ F s t) (D r t) r) (r : ℝ) :
    HasDerivAt (fun s ↦ (∫ t in 0..π, F s t) / π) ((∫ t in 0..π, D r t) / π) r := by
  obtain ⟨B,hB⟩ := ((isCompact_closedBall r 1).prod (isCompact_uIcc (a := 0) (b := π)))
    |>.exists_bound_of_continuousOn hD.continuousOn
  have hDr : Continuous (D r) := hD.comp (continuous_const.prodMk continuous_id)
  exact ((intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.closedBall_mem_nhds r zero_lt_one) (Eventually.of_forall fun s ↦ (hF s).aestronglyMeasurable)
    ((hF r).intervalIntegrable 0 π) hDr.aestronglyMeasurable
    (Eventually.of_forall fun t ht s hs ↦ hB (s,t) ⟨hs,uIoc_subset_uIcc ht⟩)
    (intervalIntegrable_const (c := B)) (Eventually.of_forall fun t _ s _ ↦ hd s t)).2).div_const π

/-- The radial Bessel equation for the real parameter restriction of the complex Bessel
function. The polynomial form includes the origin. -/
theorem besselJ_int_radial_ode (m : ℤ) (r : ℝ) :
    let J := fun x : ℝ ↦ besselJ m x
    (r : ℂ)^2 * deriv (deriv J) r + r * deriv J r + ((r : ℂ)^2 - (m : ℂ)^2) * J r = 0 := by
  let θ (s t : ℝ) := s * Real.sin t - m*t
  let F (s t : ℝ) := Real.cos (θ s t)
  let D (s t : ℝ) := -Real.sin (θ s t) * Real.sin t
  let H (s t : ℝ) := -Real.cos (θ s t) * Real.sin t ^ 2
  let f (s : ℝ) := (∫ t in 0..π, F s t) / π
  let d (s : ℝ) := (∫ t in 0..π, D s t) / π
  let h (s : ℝ) := (∫ t in 0..π, H s t) / π
  have hθ (s t : ℝ) : HasDerivAt (fun v ↦ θ v t) (Real.sin t) s := by
    simpa [θ] using ((hasDerivAt_id s).mul_const (Real.sin t)).sub_const ((m:ℝ)*t)
  have hf (s : ℝ) : HasDerivAt f (d s) s := by
    apply deriv_angle_integral (F := F) (D := D)
    · intro z; dsimp [F,θ]; fun_prop
    · dsimp [Function.uncurry,D,θ]; fun_prop
    · intro v t; exact (hθ v t).cos
  have hd (s : ℝ) : HasDerivAt d (h s) s := by
    apply deriv_angle_integral (F := D) (D := H)
    · intro z; dsimp [D,θ]; fun_prop
    · dsimp [Function.uncurry,H,θ]; fun_prop
    · intro v t
      convert ((hθ v t).sin.neg.mul_const (Real.sin t)) using 1
      dsimp [H]; ring
  have hJ : (fun s : ℝ ↦ besselJ m s) = fun s ↦ (f s : ℂ) :=
    funext (besselJ_eq_integral_cos m)
  have hJ' : deriv (fun s ↦ (f s : ℂ)) = fun s ↦ (d s : ℂ) :=
    funext fun s ↦ ((hf s).ofReal_comp).deriv
  let P (t : ℝ) := (r * Real.cos t + m) * Real.sin (θ r t)
  let Q (t : ℝ) := r^2 * H r t + r * D r t + (r^2 - (m:ℝ)^2) * F r t
  have hP (t : ℝ) : HasDerivAt P (Q t) t := by
    have ht : HasDerivAt (θ r) (r*Real.cos t - m) t := by
      simpa [θ, Pi.sub_def] using ((Real.hasDerivAt_sin t).const_mul r).sub ((hasDerivAt_id t).const_mul (m:ℝ))
    convert (((Real.hasDerivAt_cos t).const_mul r).add_const (m:ℝ)).mul ht.sin using 1
    dsimp [P,Q,H,F,D,θ]
    linear_combination -r^2 * Real.cos (r * Real.sin t - m*t) * (Real.sin_sq_add_cos_sq t)
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hP t) ((show Continuous Q by dsimp [Q,H,F,D,θ]; fun_prop).intervalIntegrable 0 π)
  have hsin : Real.sin ((m : ℝ) * π) = 0 := Real.sin_int_mul_pi m
  have hzero : P π - P 0 = 0 := by simp [P,θ,hsin]
  rw [hzero] at hI
  dsimp only [Q] at hI
  have h₁ := (show Continuous (fun t ↦ r^2 * H r t) by dsimp [H,θ]; fun_prop).intervalIntegrable
    (μ := volume) 0 π
  have h₂ := (show Continuous (fun t ↦ r * D r t) by dsimp [D,θ]; fun_prop).intervalIntegrable
    (μ := volume) 0 π
  have h₃ := (show Continuous (fun t ↦ (r^2 - (m:ℝ)^2) * F r t) by dsimp [F,θ]; fun_prop)
    |>.intervalIntegrable (μ := volume) 0 π
  rw [intervalIntegral.integral_add (h₁.add h₂) h₃, intervalIntegral.integral_add h₁ h₂,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hI
  dsimp only
  rw [hJ,hJ',((hd r).ofReal_comp).deriv]
  have hr : r^2 * h r + r * d r + (r^2 - (m:ℝ)^2) * f r = 0 := by
    dsimp only [f,d,h]
    field_simp
    linear_combination hI
  rw [besselJ_eq_integral_cos m r]
  change (r:ℂ)^2 * ↑(h r) + ↑r * ↑(d r) + ((r:ℂ)^2 - (m:ℂ)^2) * ↑(f r) = 0
  exact_mod_cast hr

private theorem besselJ_ofNat_ne_zero_near_zero (n : ℕ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, besselJ n r ≠ 0 := by
  let G := regularizedHGFun 0 ({(n : ℂ) + 1} : Multiset ℂ)
  have hG : G 0 ≠ 0 := by
    simp [G, regularizedHGFun_zero, regularizedHGFunCoeff, Complex.Gamma_nat_eq_factorial,
      Nat.factorial_ne_zero]
  have hc : ContinuousAt (fun r : ℝ ↦ G (-((r : ℂ)/2)^2)) 0 := by
    apply (analyticAt_regularizedHGFun_zero _).continuousAt.comp
    fun_prop
  have hG' : ∀ᶠ r : ℝ in 𝓝 0, G (-((r : ℂ)/2)^2) ≠ 0 :=
    hc.eventually_ne (by simpa using hG)
  filter_upwards [hG'.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with r hg hr
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (show 0 < r from hr).ne'
  simp only [besselJ, Complex.cpow_natCast]
  exact mul_ne_zero (pow_ne_zero _ (div_ne_zero hr' (by norm_num))) hg

/-- Every integer-order mode is nonzero throughout a sufficiently small positive interval. -/
theorem besselJ_int_ne_zero_near_zero (m : ℤ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, besselJ m r ≠ 0 := by
  obtain hm | hm := le_or_gt 0 m
  · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hm
    exact_mod_cast besselJ_ofNat_ne_zero_near_zero n
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hm.le)
    have h : m = -(n : ℤ) := by omega
    subst m
    filter_upwards [besselJ_ofNat_ne_zero_near_zero n] with r hr
    rw [Int.cast_neg, besselJ_neg_int]
    exact mul_ne_zero (zpow_ne_zero _ (by norm_num)) (by simpa using hr)

end CriticalPoint
