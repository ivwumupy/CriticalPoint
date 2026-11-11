module

public import CriticalPoint.Analysis.AngularKernelInnerBound
import CriticalPoint.Analysis.BesselTurningPointBound
import Mathlib.Tactic

/-! Large-radius estimates for the angular recovery kernel. -/

@[expose] public noncomputable section

open Real Complex Set MeasureTheory
namespace CriticalPoint

private abbrev RJ (k : ℤ) (s : ℝ) := (besselJ k s).re

private theorem continuous_RJ (k : ℤ) : Continuous (RJ k) :=
  continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_besselJ_re_adjacent k s).continuousAt

private theorem ofReal_RJ (k : ℤ) (s : ℝ) : (RJ k s : ℂ) = besselJ k s := by
  simp [RJ, besselJ_eq_integral_cos]

private def weight (k l : ℝ) (t : ℝ) :=
  (k - 2) * Real.sin t * Real.cos t * Real.cos (l*t) -
    l * Real.cos t ^ 2 * Real.sin (l*t)

private theorem angular_ibp (k : ℤ) (l r : ℝ) :
    2*r*(∫ t in (0:ℝ)..π/2, RJ (k-1) (2*r*Real.cos t) *
        (Real.sin t * Real.cos t ^ 2 * Real.cos (l*t))) =
      RJ k (2*r) + ∫ t in (0:ℝ)..π/2, RJ k (2*r*Real.cos t) * weight k l t := by
  let x := fun t ↦ 2*r*Real.cos t
  let f := fun t ↦ RJ k (x t) * (Real.cos t ^ 2 * Real.cos (l*t))
  let a := fun t ↦ RJ (k-1) (x t) * (Real.sin t * Real.cos t ^ 2 * Real.cos (l*t))
  let b := fun t ↦ RJ k (x t) * weight k l t
  have hd (t : ℝ) : HasDerivAt f (b t - 2*r*a t) t := by
    have hx := (Real.hasDerivAt_cos t).const_mul (2*r)
    have hJ := (hasDerivAt_besselJ_re_adjacent k (x t)).comp t hx
    have hf := hJ.mul (((Real.hasDerivAt_cos t).pow 2).mul
      (((hasDerivAt_id t).const_mul l).cos))
    convert hf using 1
    · rfl
    dsimp [a,b,x,weight,RJ]
    have he := besselJ_re_adjacent_sum k (2*r*Real.cos t)
    linear_combination -(Real.sin t * Real.cos t * Real.cos (l*t) / 2) * he
  have hc : Continuous x := by dsimp [x]; fun_prop
  have ha : Continuous a := ((continuous_RJ _).comp hc).mul (by fun_prop)
  have hb : Continuous b := ((continuous_RJ _).comp hc).mul (by unfold weight; fun_prop)
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
    ((hb.sub (continuous_const.mul ha)).intervalIntegrable 0 (π/2))
  rw [intervalIntegral.integral_sub (hb.intervalIntegrable ..) ((ha.intervalIntegrable ..).const_mul _),
    intervalIntegral.integral_const_mul] at H
  simp [f,x] at H
  change 2*r*(∫ t in (0:ℝ)..π/2, a t) = RJ k (2*r) + ∫ t in (0:ℝ)..π/2, b t
  linarith only [H]

/-- Integration by parts at adjacent order, as in (A.13). -/
theorem angularRecoveryKernel_parts (m j : ℤ) (r : ℝ) :
    (r:ℂ) * angularRecoveryKernel m j r =
      ((4 * (besselJ (m+j-2 : ℤ) (↑(2*r))).re + 4 * ∫ t in (0:ℝ)..π/2,
        (besselJ (m+j-2 : ℤ) (↑(2*r*Real.cos t))).re *
          (((m+j-4 : ℤ):ℝ) * Real.sin t * Real.cos t * Real.cos (((m-j : ℤ):ℝ)*t) -
           ((m-j : ℤ):ℝ) * Real.cos t ^ 2 * Real.sin (((m-j : ℤ):ℝ)*t)) : ℝ) : ℂ) := by
  rw [angularRecoveryKernel, show angularKernelProfile (m-j) =
      fun ρ ↦ ((ρ * Real.cos (((m-j:ℤ):ℝ) * Real.arccos (ρ/2)) : ℝ) : ℂ) from rfl,
    hankelTransform_angularKernel]
  have he (t : ℝ) : besselJ (m+j-3 : ℤ) (↑(2*r*Real.cos t)) *
      ((Real.sin t * Real.cos t ^ 2 * Real.cos (((m-j:ℤ):ℝ)*t) : ℝ) : ℂ) =
      ((RJ (m+j-3) (2*r*Real.cos t) *
      (Real.sin t * Real.cos t ^ 2 * Real.cos (((m-j:ℤ):ℝ)*t)) : ℝ) : ℂ) := by
    exact (congrArg (fun z ↦ z * _) (ofReal_RJ _ _).symm).trans (Complex.ofReal_mul _ _).symm
  simp_rw [he, intervalIntegral.integral_ofReal]
  have h := angular_ibp (m+j-2) ((m-j:ℤ):ℝ) r
  rw [show m+j-2-1 = m+j-3 by omega] at h
  unfold weight at h
  rw [show ((m+j-2 : ℤ):ℝ) - 2 = ((m+j-4 : ℤ):ℝ) by push_cast; ring] at h
  rw [← Complex.ofReal_ofNat (n := 8), ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    Complex.ofReal_inj]
  change r * (8 * _) = 4 * RJ _ _ + 4 * _
  linarith only [h]

private theorem weight_bound (k l t : ℝ) (hc : 0 ≤ Real.cos t) :
    |weight k l t| ≤ (|k-2| + |l|) * Real.cos t := by
  have c := Real.cos_le_one t
  have h₁ : |(k-2)*Real.sin t*Real.cos t*Real.cos (l*t)| ≤ |k-2| * Real.cos t := by
    simp only [abs_mul, abs_of_nonneg hc]
    apply (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)) hc
  have h₂ : |l*Real.cos t^2*Real.sin (l*t)| ≤ |l| * Real.cos t := by
    simp only [abs_mul, abs_pow, abs_of_nonneg hc]
    apply (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans
    exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hc (sub_nonneg.mpr c)]) (abs_nonneg _)
  exact (abs_sub _ _).trans (by linarith only [h₁,h₂])

private theorem angular_weighted_bound {D r : ℝ} (hD : 0 ≤ D) (hr : 0 < r)
    {g : ℝ → ℝ → ℝ} (hg : ∀ t x, 0 < x → |g t x| ≤ D / √x) (k l : ℝ) :
    |∫ t in (0:ℝ)..π/2, g t (2*r*Real.cos t) * weight k l t| ≤
      (D / √r * (|k-2|+|l|)) * (π/2) := by
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := π/2) (f := fun t ↦ g t (2*r*Real.cos t) * weight k l t)
    (C := D / √r * (|k-2|+|l|)) (fun t ht ↦ by
      rw [uIoc_of_le (by positivity)] at ht
      have hc := Real.cos_nonneg_of_mem_Icc (show t ∈ Icc (-(π/2)) (π/2) from
        ⟨by linarith [ht.1,Real.pi_pos], ht.2⟩)
      have hw := weight_bound k l t hc
      rw [Real.norm_eq_abs,abs_mul]
      rcases eq_or_lt_of_le hc with hz | hpos
      · rw [← hz,mul_zero] at hw
        rw [le_antisymm hw (abs_nonneg _),mul_zero]; positivity
      have hcos := Real.cos_le_one t
      have hs : √r * Real.cos t ≤ √(2*r*Real.cos t) := by
        apply (Real.le_sqrt (by positivity) (by positivity)).2
        rw [mul_pow,Real.sq_sqrt hr.le]
        nlinarith [mul_nonneg (mul_nonneg hr.le hc) (sub_nonneg.mpr hcos)]
      calc
        _ ≤ D / √(2*r*Real.cos t) * ((|k-2|+|l|)*Real.cos t) :=
          mul_le_mul (hg t _ (by positivity)) hw (abs_nonneg _) (by positivity)
        _ ≤ _ := by
          rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
          calc
            _ = (D*(|k-2|+|l|))*(√r*Real.cos t) := by ring
            _ ≤ _ := by exact mul_le_mul_of_nonneg_left hs (by positivity))
  simpa [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ π/2 by positivity)] using hh

private def partsValue (k : ℤ) (l r : ℝ) :=
  4 * RJ k (2*r) + 4 * ∫ t in (0:ℝ)..π/2, RJ k (2*r*Real.cos t) * weight k l t

private theorem parts_eq (m j : ℤ) (r : ℝ) :
    (r:ℂ)*angularRecoveryKernel m j r = ((partsValue (m+j-2) (m-j : ℤ) r : ℝ):ℂ) := by
  unfold partsValue weight
  rw [show ((m+j-2 : ℤ):ℝ) - 2 = ((m+j-4 : ℤ):ℝ) by push_cast; ring]
  exact angularRecoveryKernel_parts m j r

private theorem partsValue_bound {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ (k : ℤ) x, 0 < x → |RJ k x| ≤ C * (1 + |(k:ℝ)|) / √x)
    (k : ℤ) (l r : ℝ) (hr : 0 < r) :
    |partsValue k l r| ≤ 4*C*(1+|(k:ℝ)|)*(1+(|(k:ℝ)-2|+|l|)*(π/2))/√r := by
  let D := C*(1+|(k:ℝ)|)
  have hv : |RJ k (2*r)| ≤ D / √r := (hB k _ (by positivity)).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (Real.sqrt_le_sqrt (by linarith)))
  have hi := angular_weighted_bound (D := D) (g := fun _ ↦ RJ k) (by dsimp [D]; positivity)
    hr (fun _ ↦ hB k) (k:ℝ) l
  apply (abs_add_le _ _).trans
  simp only [abs_mul,show |(4:ℝ)| = 4 by norm_num]
  calc
    _ ≤ 4*(D/√r) + 4*((D/√r*(|(k:ℝ)-2|+|l|))*(π/2)) := by linarith only [hi,hv]
    _ = _ := by dsimp [D]; ring

private theorem order_bound (m j : ℤ) :
    (1+|((m+j-2:ℤ):ℝ)|)*(1+(|((m+j-2:ℤ):ℝ)-2|+|((m-j:ℤ):ℝ)|)*(π/2)) ≤
    (5+|(j:ℝ)|)^2*(1+π)*(1+|(m:ℝ)|)^2 := by
  push_cast
  let M := 1+|(m:ℝ)|
  let K := 5+|(j:ℝ)|
  have ha : |(m:ℝ)+j-2| ≤ |(m:ℝ)|+|(j:ℝ)|+2 := by
    exact (abs_sub _ _).trans (by linarith [abs_add_le (m:ℝ) (j:ℝ), (show |(2:ℝ)| = 2 by norm_num)])
  have hb : |(m:ℝ)+j-2-2| ≤ |(m:ℝ)|+|(j:ℝ)|+4 := by
    exact (abs_sub _ _).trans (by linarith [show |(2:ℝ)| = 2 by norm_num])
  have hc := abs_sub (m:ℝ) (j:ℝ)
  have h₁ : 1+|(m:ℝ)+j-2| ≤ K*M := by dsimp [K,M]; nlinarith [abs_nonneg (m:ℝ),mul_nonneg (abs_nonneg (j:ℝ)) (abs_nonneg (m:ℝ))]
  have h₂ : |(m:ℝ)+j-2-2|+|(m:ℝ)-j| ≤ 2*(K*M) := by dsimp [K,M]; nlinarith [abs_nonneg (m:ℝ),mul_nonneg (abs_nonneg (j:ℝ)) (abs_nonneg (m:ℝ))]
  have h₃ : 1 ≤ K*M := by dsimp [K,M]; nlinarith [abs_nonneg (j:ℝ),abs_nonneg (m:ℝ),mul_nonneg (abs_nonneg (j:ℝ)) (abs_nonneg (m:ℝ))]
  calc
    _ ≤ (K*M)*(K*M*(1+π)) := by
      apply mul_le_mul h₁ _ (by positivity) (by linarith only [h₃])
      nlinarith only [mul_le_mul_of_nonneg_right h₂ Real.pi_pos.le,h₃]
    _ = _ := by dsimp [K,M]; ring

/-- The value estimate in (A.11), valid at every positive radius. -/
theorem angularRecoveryKernel_outer_value (j : ℤ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℤ) (r : ℝ), 0 < r →
      ‖angularRecoveryKernel m j r‖ ≤ C * (1+|(m:ℝ)|)^2 / (r*√r) := by
  obtain ⟨C,hC,hB⟩ := besselJ_value_and_derivative_bound
  refine ⟨4*C*(5+|(j:ℝ)|)^2*(1+π), by positivity, fun m r hr ↦ ?_⟩
  have hv := partsValue_bound hC.le (fun k x hx ↦
    (Complex.abs_re_le_norm _).trans (hB k x hx).1) (m+j-2) ((m-j:ℤ):ℝ) r hr
  have he := congrArg norm (parts_eq m j r)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,Complex.norm_real,Real.norm_eq_abs] at he
  have H := (le_div_iff₀ (Real.sqrt_pos.mpr hr)).mp hv
  apply (le_div_iff₀ (by positivity)).mpr
  rw [← he] at H
  nlinarith only [H,mul_le_mul_of_nonneg_left (order_bound m j) (by positivity : 0 ≤ 4*C)]

private def dJ (k : ℤ) (x : ℝ) := (RJ (k-1) x - RJ (k+1) x)/2

private theorem dJ_le (k : ℤ) (x : ℝ) : |dJ k x| ≤ 1 := by
  have h (n : ℤ) : |RJ n x| ≤ 1 := (Complex.abs_re_le_norm _).trans (norm_besselJ_int_le_one n x)
  rw [dJ,abs_div,show |(2:ℝ)| = 2 by norm_num,div_le_iff₀ (by norm_num : (0:ℝ)<2)]
  exact (abs_sub _ _).trans (by linarith [h (k-1),h (k+1)])

private def partsDerivative (k : ℤ) (l r : ℝ) :=
  4 * (2 * dJ k (2*r)) + 4 * ∫ t in (0:ℝ)..π/2,
    (dJ k (2*r*Real.cos t) * (2*Real.cos t)) * weight k l t

private theorem parts_hasDerivAt (k : ℤ) (l r : ℝ) :
    HasDerivAt (partsValue k l) (partsDerivative k l r) r := by
  let F (s t : ℝ) := RJ k (2*s*Real.cos t)*weight k l t
  let G (s t : ℝ) := (dJ k (2*s*Real.cos t)*(2*Real.cos t))*weight k l t
  have hd (s t : ℝ) : HasDerivAt (fun x ↦ F x t) (G s t) s := by
    convert ((hasDerivAt_besselJ_re_adjacent k (2*s*Real.cos t)).comp s
      (((hasDerivAt_id s).const_mul 2).mul_const (Real.cos t))).mul_const (weight k l t) using 1
    · rfl
    · dsimp [G,dJ,RJ]; ring
  have hw : Continuous (weight k l) := by unfold weight; fun_prop
  have hF (s : ℝ) : Continuous (F s) := ((continuous_RJ k).comp (by fun_prop)).mul hw
  have hJ : Continuous (dJ k) := ((continuous_RJ _).sub (continuous_RJ _)).div_const _
  have hG (s : ℝ) : Continuous (G s) :=
    (((hJ.comp (by fun_prop)).mul (continuous_const.mul Real.continuous_cos))).mul hw
  have hI := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (s := univ) (x₀ := r) (a := 0) (b := π/2) (μ := volume)
    (bound := fun t ↦ 2*|weight k l t|) Filter.univ_mem
    (Filter.Eventually.of_forall fun s ↦ (hF s).aestronglyMeasurable)
    ((hF r).intervalIntegrable ..) (hG r).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t _ s _ ↦ by
      dsimp [G]; rw [abs_mul,abs_mul,abs_mul,show |(2:ℝ)| = 2 by norm_num]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      calc _ ≤ 1*(2*1) := mul_le_mul (dJ_le _ _) (by linarith [Real.abs_cos_le_one t]) (by positivity) zero_le_one
           _ = _ := by ring)
    ((continuous_const.mul hw.abs).intervalIntegrable ..)
    (Filter.Eventually.of_forall fun t _ s _ ↦ hd s t)).2
  have h0 := (hasDerivAt_besselJ_re_adjacent k (2*r)).comp r ((hasDerivAt_id r).const_mul 2)
  convert (h0.const_mul 4).add (hI.const_mul 4) using 1
  · rfl
  · dsimp [partsDerivative,G,dJ,RJ]; ring

private theorem partsDerivative_bound {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ (k : ℤ) x, 0 < x → |dJ k x| ≤ C * (1 + |(k:ℝ)|) / √x)
    (k : ℤ) (l r : ℝ) (hr : 0 < r) :
    |partsDerivative k l r| ≤ 8*C*(1+|(k:ℝ)|)*(1+(|(k:ℝ)-2|+|l|)*(π/2))/√r := by
  let D := C*(1+|(k:ℝ)|)
  have hv : |dJ k (2*r)| ≤ D / √r := (hB k _ (by positivity)).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (Real.sqrt_le_sqrt (by linarith)))
  have hG (t x : ℝ) (hx : 0 < x) :
      |dJ k x * (2*Real.cos t)| ≤ (2*D) / √x := by
    rw [abs_mul,abs_mul,show |(2:ℝ)| = 2 by norm_num]
    calc _ ≤ (D/√x)*(2*1) := mul_le_mul (hB k x hx)
            (by linarith [Real.abs_cos_le_one t]) (by positivity) (by dsimp [D]; positivity)
         _ = _ := by ring
  have hi := angular_weighted_bound (D := 2*D) (g := fun t x ↦ dJ k x*(2*Real.cos t))
    (by dsimp [D]; positivity) hr hG (k:ℝ) l
  apply (abs_add_le _ _).trans
  simp only [abs_mul,show |(4:ℝ)| = 4 by norm_num,show |(2:ℝ)| = 2 by norm_num]
  calc _ ≤ 4*(2*(D/√r))+4*(((2*D)/√r*(|(k:ℝ)-2|+|l|))*(π/2)) := by linarith only [hi,hv]
       _ = _ := by dsimp [D]; ring

/-- The derivative estimate in (A.11) for the complex-valued radial kernel. -/
theorem angularRecoveryKernel_outer_deriv (j : ℤ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℤ) (r : ℝ), 1 ≤ r →
      ‖deriv (angularRecoveryKernel m j) r‖ ≤ C*(1+|(m:ℝ)|)^2/(r*√r) := by
  obtain ⟨C,hC,hB⟩ := besselJ_value_and_derivative_bound
  let K := (5+|(j:ℝ)|)^2*(1+π)
  refine ⟨12*C*K,by dsimp [K]; positivity,fun m r hr ↦ ?_⟩
  have hp : 0 < r := lt_of_lt_of_le zero_lt_one hr
  let k := m+j-2
  let l : ℝ := (m-j:ℤ)
  let F := partsValue k l
  let D := partsDerivative k l r
  have hd : HasDerivAt F D r := parts_hasDerivAt k l r
  have hv := partsValue_bound hC.le (fun n x hx ↦
    (Complex.abs_re_le_norm _).trans (hB n x hx).1) k l r hp
  have hD := partsDerivative_bound hC.le (fun n x hx ↦ by
    simpa only [dJ,RJ,(hasDerivAt_besselJ_re_adjacent n x).deriv] using (hB n x hx).2) k l r hp
  let Q := C*K*(1+|(m:ℝ)|)^2
  have hO : (1+|(k:ℝ)|)*(1+(|(k:ℝ)-2|+|l|)*(π/2)) ≤ K*(1+|(m:ℝ)|)^2 := order_bound m j
  have fv : |F r| * √r ≤ 4*Q := by
    have h := (le_div_iff₀ (Real.sqrt_pos.mpr hp)).mp hv
    dsimp only [F,Q]; nlinarith only [h,mul_le_mul_of_nonneg_left hO (by positivity : 0 ≤ 4*C)]
  have fd : |D| * √r ≤ 8*Q := by
    have h := (le_div_iff₀ (Real.sqrt_pos.mpr hp)).mp hD
    dsimp only [D,Q]; nlinarith only [h,mul_le_mul_of_nonneg_left hO (by positivity : 0 ≤ 8*C)]
  have he : (fun s : ℝ ↦ ((F s / s : ℝ):ℂ)) =ᶠ[nhds r] angularRecoveryKernel m j := by
    filter_upwards [lt_mem_nhds hp] with s hs
    rw [Complex.ofReal_div, div_eq_iff (Complex.ofReal_ne_zero.mpr hs.ne'), mul_comm]
    exact (parts_eq m j s).symm
  have hh := ((hd.div (hasDerivAt_id r) hp.ne').ofReal_comp.congr_of_eventuallyEq he.symm).deriv
  rw [hh,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_pow]
  simp only [id_eq,mul_one,abs_of_pos hp]
  apply (div_le_div_iff₀ (sq_pos_of_pos hp) (by positivity)).mpr
  have ha : |D*r-F r| ≤ |D| * r+|F r| := by simpa [abs_mul,abs_of_pos hp] using abs_sub (D*r) (F r)
  have hgain : |F r| * √r ≤ (4*Q)*r := by
    apply fv.trans; exact le_mul_of_one_le_right (by dsimp [Q,K]; positivity) hr
  have hbound : |D*r-F r| * √r ≤ (12*Q)*r := by
    nlinarith only [mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg r),
      mul_le_mul_of_nonneg_right fd hp.le,hgain]
  dsimp only [Q] at hbound
  nlinarith only [mul_le_mul_of_nonneg_right hbound hp.le]

end CriticalPoint
