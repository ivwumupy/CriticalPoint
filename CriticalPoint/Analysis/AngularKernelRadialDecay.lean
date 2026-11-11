module

public import CriticalPoint.Analysis.AngularKernelRadialOperator
import CriticalPoint.Analysis.BesselTurningPointBound
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! Twice-integrated angular representation for the residual in (A.12). -/

@[expose] public noncomputable section
open Set Filter Real Complex MeasureTheory
namespace CriticalPoint

private abbrev J (n : ℤ) (x : ℝ) := (besselJ n x).re
private abbrev sn := Real.sin
private abbrev cs := Real.cos

private theorem ibp (n : ℤ) (r : ℝ) {p d : ℝ → ℝ}
    (hd : ∀ t, HasDerivAt p (d t) t) (hc : Continuous d) :
    2*r*(∫ t in (0:ℝ)..π/2, J (n-1) (2*r*cs t)*(sn t*cs t*p t)) =
      J n (2*r)*p 0 + ∫ t in (0:ℝ)..π/2, J n (2*r*cs t)*(cs t*d t+((n:ℝ)-1)*sn t*p t) := by
  let x := fun t ↦ 2*r*cs t
  let A := fun t ↦ J (n-1) (x t)*(sn t*cs t*p t)
  let B := fun t ↦ J n (x t)*(cs t*d t+((n:ℝ)-1)*sn t*p t)
  let F := fun t ↦ J n (x t)*(cs t*p t)
  have hp : Continuous p := continuous_iff_continuousAt.mpr fun t ↦ (hd t).continuousAt
  have hJ (k : ℤ) : Continuous (fun t ↦ J k (x t)) :=
    (continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_besselJ_re_adjacent k s).continuousAt).comp
      (continuous_const.mul Real.continuous_cos)
  have hA : Continuous A := (hJ _).mul ((Real.continuous_sin.mul Real.continuous_cos).mul hp)
  have hB : Continuous B := (hJ _).mul ((Real.continuous_cos.mul hc).add
    ((continuous_const.mul Real.continuous_sin).mul hp))
  have hf (t : ℝ) : HasDerivAt F (B t-2*r*A t) t := by
    convert ((hasDerivAt_besselJ_re_adjacent n (x t)).comp t
      ((Real.hasDerivAt_cos t).const_mul (2*r))).mul ((Real.hasDerivAt_cos t).mul (hd t)) using 1
    · rfl
    · dsimp [A,B,x,J,sn,cs]
      linear_combination -(Real.sin t*p t/2)*besselJ_re_adjacent_sum n (2*r*Real.cos t)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hf t)
    ((hB.sub (continuous_const.mul hA)).intervalIntegrable 0 (π/2))
  rw [intervalIntegral.integral_sub (hB.intervalIntegrable ..) ((hA.intervalIntegrable ..).const_mul _),
    intervalIntegral.integral_const_mul] at h
  simp [F,x,cs] at h
  change 2*r*(∫ t in (0:ℝ)..π/2,A t) = J n (2*r)*p 0 + ∫ t in (0:ℝ)..π/2,B t
  linarith only [h]

private def P (l t : ℝ) := sn t^2*cs t*cs (l*t)
private def Q (n l t : ℝ) :=
  (2*cs t^2 + (n-2)*sn t^2)*cs (l*t) - l*sn t*cs t*sn (l*t)
private def dQ (n l t : ℝ) :=
  (-4*cs t*sn t+2*(n-2)*sn t*cs t)*cs (l*t) -
    (2*cs t^2+(n-2)*sn t^2)*l*sn (l*t) -
    l*(cs t^2-sn t^2)*sn (l*t) - l^2*sn t*cs t*cs (l*t)

private theorem residual_parts (n : ℤ) (l r : ℝ) :
    (2*r)^2 * (∫ t in (0:ℝ)..π/2,
      J (n-1) (2*r*cs t)*(sn t^3*cs t^2*cs (l*t))) =
    2*J (n+1) (2*r) + ∫ t in (0:ℝ)..π/2,
      J (n+1) (2*r*cs t)*(cs t*dQ n l t + (n:ℝ)*sn t*Q n l t) := by
  let d (t : ℝ) := 2*sn t*cs t^2*cs (l*t) - sn t^3*cs (l*t) - l*sn t^2*cs t*sn (l*t)
  have hlt (t : ℝ) : HasDerivAt (fun x ↦ l*x) l t := by simpa using (hasDerivAt_id t).const_mul l
  have hp (t : ℝ) : HasDerivAt (P l) (d t) t := by
    convert ((((Real.hasDerivAt_sin t).pow 2).mul (Real.hasDerivAt_cos t)).mul (hlt t).cos) using 1
    · rfl
    · dsimp [d,sn,cs]; ring
  have hq (t : ℝ) : HasDerivAt (Q n l) (dQ n l t) t := by
    have hc := Real.hasDerivAt_cos t
    have hs := Real.hasDerivAt_sin t
    convert (((((hc.pow 2).const_mul 2).add ((hs.pow 2).const_mul ((n:ℝ)-2))).mul (hlt t).cos).sub
      ((((hs.const_mul l).mul hc).mul (hlt t).sin))) using 1
    · rfl
    · dsimp [dQ,sn,cs]; ring
  have h₁ := ibp n r hp (show Continuous d by dsimp [d,sn,cs]; fun_prop)
  have h₂ := ibp (n+1) r hq (show Continuous (dQ n l) by unfold dQ; dsimp [sn,cs]; fun_prop)
  have hA (t : ℝ) : sn t*cs t*P l t = sn t^3*cs t^2*cs (l*t) := by unfold P; ring
  have hB (t : ℝ) : cs t*d t+((n:ℝ)-1)*sn t*P l t = sn t*cs t*Q n l t := by dsimp [d,P,Q]; ring
  simp only [hA,hB,show P l 0 = 0 by simp [P,sn],mul_zero,zero_add] at h₁
  simp only [add_sub_cancel_right,Int.cast_add,Int.cast_one,add_sub_cancel_right,
    show Q n l 0 = 2 by simp [Q,sn,cs]] at h₂
  linear_combination (2*r)*h₁ + h₂

private def angularConstant :=
  1 + √π * |∫ u in (0:ℝ)..π/2, u^(-(1/2):ℝ)|

private theorem angular_bound {r D B : ℝ} (hr : 0 < r) (hD : 0 ≤ D) (hB : 0 ≤ B)
    {f w : ℝ → ℝ} (hf : Continuous f) (hw : Continuous w)
    (hdec : ∀ x, 0 < x → |f x| ≤ D / √x) (hwb : ∀ t, |w t| ≤ B) :
    |∫ t in (0:ℝ)..π/2, f (2*r*cs t)*w t| ≤ angularConstant*D*B/√r := by
  let b := π/2
  let a := D*B*√π/√r
  have hb : 0 < b := by dsimp [b]; positivity
  have ha : 0 ≤ a := by dsimp [a]; positivity
  let g (u : ℝ) := f (2*r*cs (b-u))*w (b-u)
  have hc : Continuous g := by dsimp [g,cs]; fun_prop
  have eq : (∫ u in (0:ℝ)..b, g u) = ∫ t in (0:ℝ)..π/2,f (2*r*cs t)*w t := by
    simpa [g,b] using
      (intervalIntegral.integral_comp_sub_left (fun t ↦ f (2*r*cs t)*w t) (a := 0) (b := b) b)
  rw [← eq]
  have hint := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := b)
    (by norm_num : (-1:ℝ) < -(1/2:ℝ))
  have hmono : (∫ u in (0:ℝ)..b, |g u|) ≤ ∫ u in (0:ℝ)..b, a*u^(-(1/2):ℝ) := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo hb.le (hc.abs.intervalIntegrable ..) (hint.const_mul a)
    intro u hu
    have hpos := Real.sin_pos_of_pos_of_lt_pi hu.1 (by dsimp [b] at hu; linarith [hu.2,Real.pi_pos])
    have hchord := Real.mul_le_sin hu.1.le hu.2.le
    have hsq : r*u ≤ π*(2*r*sn u) := by
      have hz : 2*u ≤ π*sn u := by
        have hh := (div_le_iff₀ Real.pi_pos).mp (show 2*u/π ≤ sn u by convert hchord using 1; ring)
        linarith only [hh]
      nlinarith only [mul_le_mul_of_nonneg_left hz hr.le,mul_nonneg hr.le hu.1.le]
    have hs : √r*√u ≤ √π*√(2*r*sn u) := by
      rw [← Real.sqrt_mul hr.le,← Real.sqrt_mul Real.pi_pos.le]
      exact Real.sqrt_le_sqrt hsq
    dsimp only [g,b,cs]
    rw [Real.cos_pi_div_two_sub,abs_mul,Real.rpow_neg hu.1.le,← Real.sqrt_eq_rpow]
    calc
      _ ≤ (D/√(2*r*sn u))*B := mul_le_mul (hdec _ (by positivity)) (hwb _) (abs_nonneg _) (by positivity)
      _ ≤ _ := by
        dsimp only [a]
        have hu0 : 0 < u := hu.1
        have hsn : 0 < sn u := hpos
        rw [← div_eq_mul_inv,div_mul_eq_mul_div,div_div,div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [mul_le_mul_of_nonneg_left hs (mul_nonneg hD hB)]
  apply (intervalIntegral.abs_integral_le_integral_abs hb.le).trans
  rw [intervalIntegral.integral_const_mul] at hmono
  apply hmono.trans
  calc
    _ ≤ a * |∫ u in (0:ℝ)..b, u^(-(1/2):ℝ)| := mul_le_mul_of_nonneg_left (le_abs_self _) ha
    _ ≤ _ := by
      dsimp only [a,b,angularConstant]
      apply (le_div_iff₀ (Real.sqrt_pos.mpr hr)).mpr
      field_simp
      nlinarith only [mul_nonneg hD hB]

private theorem abs_product {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) : |x*y| ≤ a*b := by
  rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

private theorem abs_sum {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) : |x+y| ≤ a+b :=
  (abs_add_le _ _).trans (add_le_add hx hy)

private theorem abs_difference {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) : |x-y| ≤ a+b :=
  (abs_sub _ _).trans (add_le_add hx hy)

private theorem residual_weight_bound (n l t : ℝ) :
    |cs t*dQ n l t + n*sn t*Q n l t| ≤ (5+|n|+|l|)^2*4 := by
  have s := Real.abs_sin_le_one t
  have c := Real.abs_cos_le_one t
  have sl := Real.abs_sin_le_one (l*t)
  have cl := Real.abs_cos_le_one (l*t)
  have s2 : |sn t^2| ≤ 1 := by rw [abs_pow]; simpa using pow_le_pow_left₀ (abs_nonneg _) s 2
  have c2 : |cs t^2| ≤ 1 := by rw [abs_pow]; simpa using pow_le_pow_left₀ (abs_nonneg _) c 2
  have hn : |n-2| ≤ |n|+2 := by simpa using abs_sub n 2
  have h2 : |(2:ℝ)| ≤ 2 := by norm_num
  have h4 : |(-4:ℝ)| ≤ 4 := by norm_num
  have hl : |l| ≤ |l| := le_rfl
  have h0 := abs_sum (abs_product h2 c2) (abs_product hn s2)
  have hQ := abs_difference (abs_product h0 cl) (abs_product (abs_product (abs_product hl s) c) sl)
  have hd0 := abs_sum (abs_product (abs_product h4 c) s)
    (abs_product (abs_product (abs_product h2 hn) s) c)
  have hd1 := abs_difference (abs_product hd0 cl) (abs_product (abs_product h0 hl) sl)
  have hd2 := abs_difference hd1 (abs_product (abs_product hl (abs_difference c2 s2)) sl)
  have hd3 := abs_difference hd2 (abs_product (abs_product (abs_product
    (show |l^2| ≤ |l|^2 by rw [abs_pow]) s) c) cl)
  have hf := abs_sum (abs_product c hd3) (abs_product (abs_product (le_refl |n|) s) hQ)
  apply hf.trans
  nlinarith only [abs_nonneg n,abs_nonneg l,sq_nonneg |n|,sq_nonneg |l|,mul_nonneg (abs_nonneg n) (abs_nonneg l)]

/-- Estimate (A.12) for the radial Bessel operator on the angular recovery kernel. -/
theorem angularRecoveryKernel_outer_radial (j : ℤ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℤ) (r : ℝ), 0 < r →
      ‖deriv (deriv (angularRecoveryKernel m j)) r + (r:ℂ)⁻¹ * deriv (angularRecoveryKernel m j) r +
        (4 - ((m+j-3:ℤ):ℂ)^2/(r:ℂ)^2)*angularRecoveryKernel m j r‖ ≤
      C*(1+|(m:ℝ)|)^3/(r^2*√r) := by
  obtain ⟨C,hC,hB⟩ := besselJ_value_and_derivative_bound
  let H := angularConstant
  have hH : 0 < H := by dsimp [H,angularConstant]; positivity
  let L := 10+2*|(j:ℝ)|
  refine ⟨8*(2+4*H)*C*L^3,by dsimp [L]; positivity,fun m r hr ↦ ?_⟩
  let n := m+j-2
  let l : ℝ := (m-j:ℤ)
  let X := 5+|(n:ℝ)|+|l|
  have hX : 1 ≤ X := by dsimp only [X]; linarith [abs_nonneg (n:ℝ),abs_nonneg l]
  let D := C*(1+|((n+1:ℤ):ℝ)|)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hBD (x : ℝ) (hx : 0 < x) : |J (n+1) x| ≤ D/√x :=
    (Complex.abs_re_le_norm _).trans (hB _ x hx).1
  have hDX : D ≤ C*X := by
    apply mul_le_mul_of_nonneg_left _ hC.le
    dsimp only [X]; push_cast
    linarith [abs_add_le (n:ℝ) 1, show |(1:ℝ)| = 1 by norm_num, abs_nonneg l]
  let w := fun t ↦ cs t*dQ n l t + (n:ℝ)*sn t*Q n l t
  have hw : Continuous w := by dsimp [w,dQ,Q,sn,cs]; fun_prop
  have hI := angular_bound hr hD (B := X^2*4) (by positivity)
    (continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_besselJ_re_adjacent (n+1) s).continuousAt)
    hw hBD (residual_weight_bound n l)
  have hJ : |J (n+1) (2*r)| ≤ D/√r := (hBD _ (by positivity)).trans
    (div_le_div_of_nonneg_left hD (by positivity) (Real.sqrt_le_sqrt (by linarith)))
  let I := ∫ t in (0:ℝ)..π/2,J (n-1) (2*r*cs t)*(sn t^3*cs t^2*cs (l*t))
  have hb : (2*r)^2*|I| ≤ 2*(D/√r)+H*D*(X^2*4)/√r := by
    have h := congrArg abs (residual_parts n l r)
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)] at h
    exact h.trans_le ((abs_add_le _ _).trans (add_le_add
      (by rw [abs_mul,show |(2:ℝ)| = 2 by norm_num]; linarith only [hJ]) hI))
  have hscaled : (2*r)^2*|I| * √r ≤ 2*D+H*D*(X^2*4) := by
    apply (le_div_iff₀ (Real.sqrt_pos.mpr hr)).mp
    convert hb using 1; ring
  have hXsq : 1 ≤ X^2 := by nlinarith [sq_nonneg (X-1)]
  have hXcub : X ≤ X^3 := by nlinarith only [mul_le_mul_of_nonneg_left hXsq (by linarith : 0 ≤ X)]
  have hpoly : 2*D+H*D*(X^2*4) ≤ (2+4*H)*C*X^3 := by
    nlinarith only [hDX,mul_le_mul_of_nonneg_left hXcub hC.le,
      mul_le_mul_of_nonneg_left hDX (mul_nonneg hH.le (sq_nonneg X))]
  have hXm : X ≤ L*(1+|(m:ℝ)|) := by
    have hn : |(m:ℝ)+j-2| ≤ |(m:ℝ)|+|(j:ℝ)|+2 := (abs_sub _ _).trans
      (by linarith [abs_add_le (m:ℝ) (j:ℝ), show |(2:ℝ)|=2 by norm_num])
    dsimp [X,n,l,L]; push_cast
    nlinarith [abs_sub (m:ℝ) (j:ℝ),abs_nonneg (m:ℝ),mul_nonneg (abs_nonneg (j:ℝ)) (abs_nonneg (m:ℝ))]
  have hmode := pow_le_pow_left₀ (by linarith : 0 ≤ X) hXm 3
  rw [angularRecoveryKernel_radial_eq m j r hr.ne']
  have he (t : ℝ) : besselJ (m+j-3 : ℤ) (↑(2*r*Real.cos t)) *
      ((Real.sin t^3 * Real.cos t^2 * Real.cos (((m-j:ℤ):ℝ)*t) : ℝ):ℂ) =
      ((J (n-1) (2*r*cs t)*(sn t^3*cs t^2*cs (l*t)) : ℝ):ℂ) := by
    have hn : n-1 = m+j-3 := by dsimp only [n]; omega
    rw [hn]
    have hreal (k : ℤ) (s : ℝ) : (J k s : ℂ) = besselJ k s := by
      simp [J,besselJ_eq_integral_cos]
    exact (congrArg (fun z ↦ z * _) (hreal _ _).symm).trans (Complex.ofReal_mul _ _).symm
  simp_rw [he,intervalIntegral.integral_ofReal]
  change ‖(32:ℂ) * (I:ℂ)‖ ≤ _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,show ‖(32:ℂ)‖=32 by norm_num]
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith only [hscaled,hpoly,mul_le_mul_of_nonneg_left hmode (by positivity : 0 ≤ (2+4*H)*C)]

end CriticalPoint
